import Mathlib


/-!
# OEIS A229607: prime array where each prime p is followed by the greatest prime < 2p

Source: https://oeis.org/A229607
Credit: Sudharsan Rajendiran

A229607 is the square array in which each row starts with the least prime not in a previous row,
and each prime `p` in a row is followed by the greatest prime `< 2p`. Clark Kimberling conjectured
that for each row `r(k)` the limit of `r(k)/2^k` exists, and that for rows 1 to 4 the limits are
`0.303976...`, `4.249137...`, `6.857407...`, `12.235210...`. We state the existence of the limit
for every row, and for rows 1 to 4 that the limit lies in the interval given by the truncated
decimals (e.g. `0.303976 ≤ c < 0.303977`). The entry also conjectures that row 1 is A006992 (true by
definition) and that column 1 is A104272 (false, as noted in the entry by Pontus von Brömssen:
column 1 is A164368); these are not included.

Conventions: rows and positions are indexed from `0` here: `T r k` is the `(k+1)`-th term of row
`r+1`, so the OEIS quantity `r(k)/2^k` (with `k ≥ 1`) is `T r (k-1) / 2^k`, i.e. we take the limit
of `T r k / 2^(k+1)`. The starts of the rows are built by structural recursion as a list.
-/

namespace OMA.S_oeis_a229607

/-- The greatest prime `< 2p` (the greatest prime `≤ 2p - 1`). -/
def step (p : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (2 * p - 1)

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

/-- `c` is the limit of `r(k)/2^k` for the row with 0-based index `r`. -/
def RowLimit (r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => (T r k : ℝ) / 2 ^ (k + 1)) Filter.atTop (nhds c)

theorem main :
    (∀ r : ℕ, ∃ c : ℝ, RowLimit r c) ∧
    (∃ c : ℝ, RowLimit 0 c ∧ (0.303976 : ℝ) ≤ c ∧ c < 0.303977) ∧
    (∃ c : ℝ, RowLimit 1 c ∧ (4.249137 : ℝ) ≤ c ∧ c < 4.249138) ∧
    (∃ c : ℝ, RowLimit 2 c ∧ (6.857407 : ℝ) ≤ c ∧ c < 6.857408) ∧
    (∃ c : ℝ, RowLimit 3 c ∧ (12.235210 : ℝ) ≤ c ∧ c < 12.235211) := by
  sorry

end OMA.S_oeis_a229607


/-! Kimberling's A229607. Every normalized row converges by monotonicity.
The numerical part uses two finite witnesses and a uniform prime-gap
estimate. The latter follows from Cully-Hugill and Lee, Table 2 at
log x₀ = 300 (arXiv:2103.05986v3), and Axler, Integers 18 (2018),
Theorem 4, quartic estimate. -/

namespace OMA.R_oeis_a229607_R1
open OMA.S_oeis_a229607 Filter Set
open scoped Topology

def H1 : Prop := ∀ i : Fin 4,
  (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤
    ((T i.val 450 : ℝ)/2^451)*(1-(201:ℝ)/10000000000)

def H2 : Prop := ∀ i : Fin 4, (T i.val 36 : ℝ) / 2^37 <
  (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i

def H3 : Prop := ∀ x : ℝ, Real.exp 300 < x → ∃ p : ℕ,
  p.Prime ∧ x*(1-1/230126000000) < p ∧ (p:ℝ) ≤ x

def H4 : Prop := ∀ x : ℝ, 1 < x → ∃ p : ℕ,
  p.Prime ∧ x < p ∧ (p:ℝ) ≤ x*(1+198.2/(Real.log x)^4)

theorem ratio_antitone (r : ℕ) : Antitone (fun k : ℕ => (T r k : ℝ) / 2^(k+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have base : T r (k+1) ≤ 2 * T r k := by
    change step^[k+1] (start r) ≤ 2 * step^[k] (start r)
    rw [Function.iterate_succ_apply']
    exact (Nat.findGreatest_le (P := Nat.Prime) _).trans (Nat.sub_le _ _)
  have bc : (T r (k+1) : ℝ) ≤ 2 * (T r k : ℝ) := by exact_mod_cast base
  change (T r (k+1) : ℝ) / 2^(k+1+1) ≤ (T r k : ℝ) / 2^(k+1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ (2 : ℝ) (k+1)]
  nlinarith [mul_le_mul_of_nonneg_right bc (show 0 ≤ (2:ℝ)^(k+1) by positivity)]

theorem ratio_bddBelow (r : ℕ) :
    BddBelow (range (fun k : ℕ => (T r k : ℝ) / 2^(k+1))) := by
  refine ⟨0, ?_⟩
  rintro y ⟨k, rfl⟩
  positivity

theorem row_limit (r : ℕ) : RowLimit r (⨅ k : ℕ, (T r k : ℝ) / 2^(k+1)) :=
  tendsto_atTop_ciInf (ratio_antitone r) (ratio_bddBelow r)

set_option maxRecDepth 20000 in
theorem budget_exists :
    ∃ B : ℕ → ℝ, B 450 = 0 ∧
      (∀ k : ℕ, 450 ≤ k → B k ≤ (201:ℝ)/10000000000) ∧
      ∀ k : ℕ, 450 ≤ k →
        B k + (if k < 3750 then (1:ℝ)/230000000000 else 900/(k:ℝ)^4) ≤ B (k+1) := by
  let B (k : ℕ) : ℝ := if k < 3750 then ((k:ℝ)-450)/230000000000
    else 3300/230000000000 + 300/3749^3 - 300/((k:ℝ)-1)^3
  refine ⟨B, by norm_num [B], ?_, ?_⟩
  · intro k _
    by_cases h : k < 3750
    · have hr : (k:ℝ) < 3750 := by exact_mod_cast h
      simp only [B, if_pos h]
      linarith
    · have hm : 0 < (k:ℝ)-1 := by
        apply sub_pos.mpr
        exact_mod_cast (show 1 < k by omega)
      have hn : 0 ≤ 300/((k:ℝ)-1)^3 := by positivity
      calc B k ≤ 3300/230000000000 + 300/3749^3 := by
             dsimp only [B]
             rw [if_neg h]
             linarith
           _ ≤ _ := by norm_num
  · intro k _
    by_cases hn : k + 1 < 3750
    · have hk : k < 3750 := by omega
      simp only [B, if_pos hk, if_pos hn, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases hk : k < 3750
      · have he : k = 3749 := by omega
        subst k
        norm_num [B]
      · have hr : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        have hkpos : (0:ℝ) < k := by linarith
        have hmpos : (0:ℝ) < (k:ℝ)-1 := by linarith
        have heq : (300/((k:ℝ)-1)^3 - 300/(k:ℝ)^3) - 900/(k:ℝ)^4 =
            300*(6*(k:ℝ)^2-8*k+3)/((k:ℝ)^4*((k:ℝ)-1)^3) := by
          field_simp [hkpos.ne', hmpos.ne'] <;> ring
        have hpos : 0 ≤ 300*(6*(k:ℝ)^2-8*k+3)/((k:ℝ)^4*((k:ℝ)-1)^3) :=
          div_nonneg (mul_nonneg (by norm_num) (by nlinarith only [sq_nonneg ((k:ℝ)-1), sq_nonneg (2*(k:ℝ)-1)])) (mul_nonneg (pow_nonneg hkpos.le _) (pow_nonneg hmpos.le _))
        simp only [B, if_neg hk, if_neg hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        linarith

theorem local_gaps (hmedium : H3) (hlarge : H4) :
    ∀ k n : ℕ, 450 ≤ k → (3:ℝ)/10 ≤ (n:ℝ)/2^(k+1) →
    (2*(n:ℝ)) * (1-(if k < 3750 then (1:ℝ)/230000000000 else 900/(k:ℝ)^4)) ≤
      (step n : ℝ) := by
  intro k n hk hfloor
  let s : ℝ := 69/100
  have hs : 0 < s := by norm_num [s]
  have hbase : (6:ℝ)/5 * 2^k ≤ 2*(n:ℝ) := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2^(k+1))).mp hfloor
    rw [pow_succ] at h
    linarith
  have hk2 : (2:ℝ)^2 ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hnn : 2 ≤ n := by
    exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have heg : Real.exp s ≤ 2 := by
    calc Real.exp s ≤ Real.exp (Real.log 2) :=
           Real.exp_le_exp.mpr (by dsimp only [s]; linarith [Real.log_two_gt_d9])
         _ = 2 := Real.exp_log (by norm_num)
  have he : Real.exp ((k:ℝ)*s) ≤ (2:ℝ)^k := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le heg _
  have greatest {p : ℕ} (hpp : p.Prime) (hp : (p:ℝ) ≤ 2*n) : (p:ℝ) ≤ step n := by
    have hle : p ≤ 2*n := by exact_mod_cast hp
    have hne : p ≠ 2*n := by
      rintro rfl
      rcases (Nat.dvd_prime hpp).mp (show 2 ∣ 2*n from dvd_mul_right 2 n) with h | h <;> omega
    have hg : p ≤ step n := Nat.le_findGreatest (by omega : p ≤ 2*n-1) hpp
    exact_mod_cast hg
  by_cases hband : k < 3750
  · rw [if_pos hband]
    have hkreal : (450:ℝ) ≤ k := by exact_mod_cast hk
    have h300 : Real.exp 300 < Real.exp ((k:ℝ)*s) := by
      apply Real.exp_lt_exp.mpr
      dsimp only [s]
      linarith
    have threshold : Real.exp 300 < 2*(n:ℝ) :=
      (h300.trans_le he).trans_le (by linarith [show 0 ≤ (2:ℝ)^k by positivity])
    obtain ⟨p,pp,pl,pu⟩ := hmedium _ threshold
    exact (show 2*(n:ℝ)*(1-1/230000000000) ≤ 2*(n:ℝ)*(1-1/230126000000) from
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)).trans (pl.le.trans (greatest pp pu))
  · rw [if_neg hband]
    let d : ℝ := 900/(k:ℝ)^4
    let x : ℝ := (2*(n:ℝ))*(1-d)
    have hk10 : (10:ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    have h10 : (10:ℝ)^4 ≤ (k:ℝ)^4 := pow_le_pow_left₀ (by norm_num) hk10 _
    have hdsmall : d ≤ 1/6 := by
      dsimp only [d]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hx : (2:ℝ)^k ≤ x := by
      calc (2:ℝ)^k ≤ ((6:ℝ)/5*2^k)*(1-d) := by
             nlinarith only [mul_le_mul_of_nonneg_right hdsmall (show 0 ≤ (2:ℝ)^k by positivity)]
           _ ≤ x := mul_le_mul_of_nonneg_right hbase (by linarith)
    have hx1 : 1 < x := by linarith
    have xp : 0 < x := by linarith
    have hlog : (k:ℝ)*s ≤ Real.log x := (Real.le_log_iff_exp_le xp).mpr (he.trans hx)
    have hrate : 198.2/(Real.log x)^4 ≤ d := by
      calc 198.2/(Real.log x)^4 ≤ 198.2/((k:ℝ)*s)^4 :=
             div_le_div_of_nonneg_left (by norm_num) (by positivity)
               (pow_le_pow_left₀ (by positivity) hlog 4)
           _ = (198.2/s^4)/(k:ℝ)^4 := by
             field_simp [hkpos.ne',hs.ne'] <;> ring
           _ ≤ d := div_le_div_of_nonneg_right (by norm_num [s]) (by positivity)
    obtain ⟨p,pp,pl,pu⟩ := hlarge x hx1
    have hmax : x*(1+d) ≤ 2*(n:ℝ) := by
      dsimp only [x]
      nlinarith [mul_nonneg (show 0 ≤ 2*(n:ℝ) by positivity) (sq_nonneg d)]
    have hp : (p:ℝ) ≤ 2*(n:ℝ) :=
      pu.trans ((mul_le_mul_of_nonneg_left (by linarith : 1+198.2/(Real.log x)^4 ≤ 1+d)
        xp.le).trans hmax)
    exact pl.le.trans (greatest pp hp)

theorem lower_uniform (hfinite : H1) (hmedium : H3) (hlarge : H4) (i : Fin 4) : ∀ k : ℕ,
    (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤ (T i.val k : ℝ)/2^(k+1) := by
  have hgap := local_gaps hmedium hlarge
  let a (k : ℕ) : ℝ := (T i.val k : ℝ)/2^(k+1)
  let L := (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i
  let d (k : ℕ) : ℝ := if k < 3750 then 1/230000000000 else 900/(k:ℝ)^4
  have hi : L ≤ a 450 * (1 - (201:ℝ)/10000000000) := hfinite i
  have hL : (3:ℝ)/10 ≤ L := by fin_cases i <;> norm_num [L]
  have a450 : 0 ≤ a 450 := by dsimp only [a]; positivity
  obtain ⟨B, hb, hmax, hinc⟩ := budget_exists
  have bound (k : ℕ) (hk : 450 ≤ k) : L ≤ a 450 * (1 - B k) :=
    hi.trans (mul_le_mul_of_nonneg_left (by linarith [hmax k hk]) a450)
  have induction_bound (k : ℕ) (hk : 450 ≤ k) : a 450 * (1 - B k) ≤ a k := by
    induction k, hk using Nat.le_induction with
    | base => simp [hb]
    | succ k hk ih =>
      have hfloor := hL.trans ((bound k hk).trans ih)
      have hg : (2 * (T i.val k : ℝ)) * (1 - d k) ≤ (step (T i.val k) : ℝ) :=
        hgap k (T i.val k) hk hfloor
      have hs : T i.val (k+1) = step (T i.val k) :=
        Function.iterate_succ_apply' step k (start i.val)
      have hn : a k * (1 - d k) ≤ a (k+1) := by
        dsimp only [a]
        rw [hs, pow_succ (2:ℝ) (k+1)]
        calc (T i.val k : ℝ) / 2^(k+1) * (1 - d k) =
              (2*(T i.val k : ℝ)*(1-d k))/(2^(k+1)*2) := by
                field_simp
                <;> ring
             _ ≤ _ := div_le_div_of_nonneg_right hg (by positivity)
      have hd : 0 ≤ d k := by dsimp only [d]; split <;> positivity
      have ha : a k ≤ a 450 := ratio_antitone i.val hk
      have hmul := mul_le_mul_of_nonneg_right ha hd
      have hb' : B k + d k ≤ B (k+1) := hinc k hk
      have hmul' := mul_le_mul_of_nonneg_left hb' a450
      nlinarith only [ih, hn, hmul, hmul']
  intro k
  change L ≤ a k
  by_cases hk : 450 ≤ k
  · exact (bound k hk).trans (induction_bound k hk)
  · have hsmall : a 450 ≤ a k := ratio_antitone i.val (by omega)
    exact hi.trans ((by linarith : a 450 * (1 - (201:ℝ)/10000000000) ≤ a 450).trans hsmall)


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a229607.main := by
  intro hfinite hupper hmedium hlarge
  have band (i : Fin 4) : ∃ c : ℝ, RowLimit i.val c ∧
      (![0.303976, 4.249137, 6.857407, 12.235210] : Fin 4 → ℝ) i ≤ c ∧
      c < (![0.303977, 4.249138, 6.857408, 12.235211] : Fin 4 → ℝ) i := by
    exact ⟨_, row_limit i.val, le_ciInf (lower_uniform hfinite hmedium hlarge i),
      (ciInf_le (ratio_bddBelow i.val) 36).trans_lt (hupper i)⟩
  exact ⟨fun r => ⟨_, row_limit r⟩, band 0, band 1, band 2, band 3⟩

end OMA.R_oeis_a229607_R1
#print axioms OMA.R_oeis_a229607_R1.main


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

def modPower (a n m : ℕ) : ℕ := modPowerAux a m 128 n

theorem modPower_spec (a n m : ℕ) : modPower a n m = a ^ n % m := by
  suffices h : ∀ fuel e, modPowerAux a m fuel e = a ^ e % m from h 128 n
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



theorem more {q e : ℕ} {fs : List (ℕ × ℕ)} (hp : q.Prime) (hs : ∀ f ∈ fs, f.1.Prime) :
    ∀ f ∈ (q,e)::fs, f.1.Prime := List.forall_mem_cons.mpr ⟨hp,hs⟩
theorem none : ∀ f ∈ ([] : List (ℕ × ℕ)), f.1.Prime := List.forall_mem_nil _

theorem c0 : Nat.Prime 29 := by decide

theorem c1 : Nat.Prime 53 := by decide

theorem c2 : Nat.Prime 103 := by decide

theorem c3 : Nat.Prime 199 := by decide

theorem c4 : Nat.Prime 397 := by decide

theorem c5 : Nat.Prime 787 := by decide

theorem c6 : Nat.Prime 2 := by decide

theorem c7 : Nat.Prime 5 := by decide

theorem c8 : Nat.Prime 157 := by decide

set_option maxRecDepth 20000 in
theorem c9 : Nat.Prime 1571 :=
  checked (a:=2) (fs:=[(2,1),(5,1),(157,1)]) (by decide) (more c6 (more c7 (more c8 none))) rfl

theorem c10 : Nat.Prime 7 := by decide

set_option maxRecDepth 20000 in
theorem c11 : Nat.Prime 3137 :=
  checked (a:=3) (fs:=[(2,6),(7,2)]) (by decide) (more c6 (more c10 none)) rfl

theorem c12 : Nat.Prime 3 := by decide

theorem c13 : Nat.Prime 11 := by decide

theorem c14 : Nat.Prime 19 := by decide

set_option maxRecDepth 20000 in
theorem c15 : Nat.Prime 6271 :=
  checked (a:=11) (fs:=[(2,1),(3,1),(5,1),(11,1),(19,1)]) (by decide) (more c6 (more c12 (more c7 (more c13 (more c14 none))))) rfl

set_option maxRecDepth 20000 in
theorem c16 : Nat.Prime 12541 :=
  checked (a:=14) (fs:=[(2,2),(3,1),(5,1),(11,1),(19,1)]) (by decide) (more c6 (more c12 (more c7 (more c13 (more c14 none))))) rfl

set_option maxRecDepth 20000 in
theorem c17 : Nat.Prime 1567 :=
  checked (a:=3) (fs:=[(2,1),(3,3),(29,1)]) (by decide) (more c6 (more c12 (more c0 none))) rfl

set_option maxRecDepth 20000 in
theorem c18 : Nat.Prime 25073 :=
  checked (a:=3) (fs:=[(2,4),(1567,1)]) (by decide) (more c6 (more c17 none)) rfl

theorem c19 : Nat.Prime 557 := by decide

set_option maxRecDepth 20000 in
theorem c20 : Nat.Prime 50131 :=
  checked (a:=2) (fs:=[(2,1),(3,2),(5,1),(557,1)]) (by decide) (more c6 (more c12 (more c7 (more c19 none)))) rfl

set_option maxRecDepth 20000 in
theorem c21 : Nat.Prime 8353 :=
  checked (a:=5) (fs:=[(2,5),(3,2),(29,1)]) (by decide) (more c6 (more c12 (more c0 none))) rfl

set_option maxRecDepth 20000 in
theorem c22 : Nat.Prime 100237 :=
  checked (a:=5) (fs:=[(2,2),(3,1),(8353,1)]) (by decide) (more c6 (more c12 (more c21 none))) rfl

theorem c23 : Nat.Prime 37 := by decide

theorem c24 : Nat.Prime 43 := by decide

set_option maxRecDepth 20000 in
theorem c25 : Nat.Prime 200467 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(7,1),(37,1),(43,1)]) (by decide) (more c6 (more c12 (more c10 (more c23 (more c24 none))))) rfl

theorem c26 : Nat.Prime 13 := by decide

theorem c27 : Nat.Prime 257 := by decide

set_option maxRecDepth 20000 in
theorem c28 : Nat.Prime 40093 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(13,1),(257,1)]) (by decide) (more c6 (more c12 (more c26 (more c27 none)))) rfl

set_option maxRecDepth 20000 in
theorem c29 : Nat.Prime 400931 :=
  checked (a:=2) (fs:=[(2,1),(5,1),(40093,1)]) (by decide) (more c6 (more c7 (more c28 none))) rfl

theorem c30 : Nat.Prime 107 := by decide

set_option maxRecDepth 20000 in
theorem c31 : Nat.Prime 1249 :=
  checked (a:=7) (fs:=[(2,5),(3,1),(13,1)]) (by decide) (more c6 (more c12 (more c26 none))) rfl

set_option maxRecDepth 20000 in
theorem c32 : Nat.Prime 801859 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(107,1),(1249,1)]) (by decide) (more c6 (more c12 (more c30 (more c31 none)))) rfl

theorem c33 : Nat.Prime 173 := by decide

set_option maxRecDepth 20000 in
theorem c34 : Nat.Prime 1603711 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(5,1),(103,1),(173,1)]) (by decide) (more c6 (more c12 (more c7 (more c2 (more c33 none))))) rfl

theorem c35 : Nat.Prime 23 := by decide

theorem c36 : Nat.Prime 83 := by decide

set_option maxRecDepth 20000 in
theorem c37 : Nat.Prime 11621 :=
  checked (a:=2) (fs:=[(2,2),(5,1),(7,1),(83,1)]) (by decide) (more c6 (more c7 (more c10 (more c36 none)))) rfl

set_option maxRecDepth 20000 in
theorem c38 : Nat.Prime 3207397 :=
  checked (a:=5) (fs:=[(2,2),(3,1),(23,1),(11621,1)]) (by decide) (more c6 (more c12 (more c35 (more c37 none)))) rfl

set_option maxRecDepth 20000 in
theorem c39 : Nat.Prime 1039 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(173,1)]) (by decide) (more c6 (more c12 (more c33 none))) rfl

set_option maxRecDepth 20000 in
theorem c40 : Nat.Prime 6414787 :=
  checked (a:=2) (fs:=[(2,1),(3,2),(7,3),(1039,1)]) (by decide) (more c6 (more c12 (more c10 (more c39 none)))) rfl

set_option maxRecDepth 20000 in
theorem c41 : Nat.Prime 12829573 :=
  checked (a:=6) (fs:=[(2,2),(3,2),(7,3),(1039,1)]) (by decide) (more c6 (more c12 (more c10 (more c39 none)))) rfl

theorem c42 : Nat.Prime 31 := by decide

set_option maxRecDepth 20000 in
theorem c43 : Nat.Prime 1117 :=
  checked (a:=2) (fs:=[(2,2),(3,2),(31,1)]) (by decide) (more c6 (more c12 (more c42 none))) rfl

set_option maxRecDepth 20000 in
theorem c44 : Nat.Prime 6703 :=
  checked (a:=5) (fs:=[(2,1),(3,1),(1117,1)]) (by decide) (more c6 (more c12 (more c43 none))) rfl

set_option maxRecDepth 20000 in
theorem c45 : Nat.Prime 1166323 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(29,1),(6703,1)]) (by decide) (more c6 (more c12 (more c0 (more c44 none)))) rfl

set_option maxRecDepth 20000 in
theorem c46 : Nat.Prime 25659107 :=
  checked (a:=2) (fs:=[(2,1),(11,1),(1166323,1)]) (by decide) (more c6 (more c13 (more c45 none))) rfl

theorem c47 : Nat.Prime 607 := by decide

set_option maxRecDepth 20000 in
theorem c48 : Nat.Prime 1321 :=
  checked (a:=13) (fs:=[(2,3),(3,1),(5,1),(11,1)]) (by decide) (more c6 (more c12 (more c7 (more c13 none)))) rfl

set_option maxRecDepth 20000 in
theorem c49 : Nat.Prime 51318209 :=
  checked (a:=3) (fs:=[(2,6),(607,1),(1321,1)]) (by decide) (more c6 (more c47 (more c48 none))) rfl

theorem c50 : Nat.Prime 89 := by decide

theorem c51 : Nat.Prime 101 := by decide

set_option maxRecDepth 20000 in
theorem c52 : Nat.Prime 102636403 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(11,1),(89,1),(101,1),(173,1)]) (by decide) (more c6 (more c12 (more c13 (more c50 (more c51 (more c33 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c53 : Nat.Prime 3433 :=
  checked (a:=5) (fs:=[(2,3),(3,1),(11,1),(13,1)]) (by decide) (more c6 (more c12 (more c13 (more c26 none)))) rfl

theorem c54 : Nat.Prime 61 := by decide

set_option maxRecDepth 20000 in
theorem c55 : Nat.Prime 4271 :=
  checked (a:=7) (fs:=[(2,1),(5,1),(7,1),(61,1)]) (by decide) (more c6 (more c7 (more c10 (more c54 none)))) rfl

set_option maxRecDepth 20000 in
theorem c56 : Nat.Prime 205272803 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(3433,1),(4271,1)]) (by decide) (more c6 (more c10 (more c53 (more c55 none)))) rfl

theorem c57 : Nat.Prime 17 := by decide

set_option maxRecDepth 20000 in
theorem c58 : Nat.Prime 407287 :=
  checked (a:=5) (fs:=[(2,1),(3,2),(11,3),(17,1)]) (by decide) (more c6 (more c12 (more c13 (more c57 none)))) rfl

set_option maxRecDepth 20000 in
theorem c59 : Nat.Prime 1629149 :=
  checked (a:=2) (fs:=[(2,2),(407287,1)]) (by decide) (more c6 (more c58 none)) rfl

set_option maxRecDepth 20000 in
theorem c60 : Nat.Prime 410545549 :=
  checked (a:=2) (fs:=[(2,2),(3,2),(7,1),(1629149,1)]) (by decide) (more c6 (more c12 (more c10 (more c59 none)))) rfl

theorem c61 : Nat.Prime 59 := by decide

theorem c62 : Nat.Prime 79 := by decide

theorem c63 : Nat.Prime 233 := by decide

set_option maxRecDepth 20000 in
theorem c64 : Nat.Prime 12583 :=
  checked (a:=5) (fs:=[(2,1),(3,3),(233,1)]) (by decide) (more c6 (more c12 (more c63 none))) rfl

set_option maxRecDepth 20000 in
theorem c65 : Nat.Prime 821091083 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(59,1),(79,1),(12583,1)]) (by decide) (more c6 (more c10 (more c61 (more c62 (more c64 none))))) rfl

theorem c66 : Nat.Prime 197 := by decide

theorem c67 : Nat.Prime 467 := by decide

set_option maxRecDepth 20000 in
theorem c68 : Nat.Prime 1642182151 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(5,2),(7,1),(17,1),(197,1),(467,1)]) (by decide) (more c6 (more c12 (more c7 (more c10 (more c57 (more c66 (more c67 none))))))) rfl

theorem c69 : Nat.Prime 433 := by decide

set_option maxRecDepth 20000 in
theorem c70 : Nat.Prime 1733 :=
  checked (a:=2) (fs:=[(2,2),(433,1)]) (by decide) (more c6 (more c69 none)) rfl

set_option maxRecDepth 20000 in
theorem c71 : Nat.Prime 5743 :=
  checked (a:=10) (fs:=[(2,1),(3,2),(11,1),(29,1)]) (by decide) (more c6 (more c12 (more c13 (more c0 none)))) rfl

set_option maxRecDepth 20000 in
theorem c72 : Nat.Prime 3284364271 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(5,1),(11,1),(1733,1),(5743,1)]) (by decide) (more c6 (more c12 (more c7 (more c13 (more c70 (more c71 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c73 : Nat.Prime 6568728541 :=
  checked (a:=6) (fs:=[(2,2),(3,1),(5,1),(11,1),(1733,1),(5743,1)]) (by decide) (more c6 (more c12 (more c7 (more c13 (more c70 (more c71 none)))))) rfl

theorem c74 : Nat.Prime 727 := by decide

set_option maxRecDepth 20000 in
theorem c75 : Nat.Prime 2909 :=
  checked (a:=2) (fs:=[(2,2),(727,1)]) (by decide) (more c6 (more c74 none)) rfl

theorem c76 : Nat.Prime 113 := by decide

set_option maxRecDepth 20000 in
theorem c77 : Nat.Prime 1583 :=
  checked (a:=5) (fs:=[(2,1),(7,1),(113,1)]) (by decide) (more c6 (more c10 (more c76 none))) rfl

set_option maxRecDepth 20000 in
theorem c78 : Nat.Prime 3167 :=
  checked (a:=5) (fs:=[(2,1),(1583,1)]) (by decide) (more c6 (more c77 none)) rfl

set_option maxRecDepth 20000 in
theorem c79 : Nat.Prime 13137457079 :=
  checked (a:=13) (fs:=[(2,1),(23,1),(31,1),(2909,1),(3167,1)]) (by decide) (more c6 (more c35 (more c42 (more c75 (more c78 none))))) rfl

theorem c80 : Nat.Prime 41 := by decide

set_option maxRecDepth 20000 in
theorem c81 : Nat.Prime 13613 :=
  checked (a:=2) (fs:=[(2,2),(41,1),(83,1)]) (by decide) (more c6 (more c80 (more c36 none))) rfl

theorem c82 : Nat.Prime 47 := by decide

set_option maxRecDepth 20000 in
theorem c83 : Nat.Prime 1693 :=
  checked (a:=2) (fs:=[(2,2),(3,2),(47,1)]) (by decide) (more c6 (more c12 (more c82 none))) rfl

set_option maxRecDepth 20000 in
theorem c84 : Nat.Prime 16931 :=
  checked (a:=2) (fs:=[(2,1),(5,1),(1693,1)]) (by decide) (more c6 (more c7 (more c83 none))) rfl

set_option maxRecDepth 20000 in
theorem c85 : Nat.Prime 26274914143 :=
  checked (a:=5) (fs:=[(2,1),(3,1),(19,1),(13613,1),(16931,1)]) (by decide) (more c6 (more c12 (more c14 (more c81 (more c84 none))))) rfl

set_option maxRecDepth 20000 in
theorem c86 : Nat.Prime 1033 :=
  checked (a:=5) (fs:=[(2,3),(3,1),(43,1)]) (by decide) (more c6 (more c12 (more c24 none))) rfl

set_option maxRecDepth 20000 in
theorem c87 : Nat.Prime 22727 :=
  checked (a:=5) (fs:=[(2,1),(11,1),(1033,1)]) (by decide) (more c6 (more c13 (more c86 none))) rfl

set_option maxRecDepth 20000 in
theorem c88 : Nat.Prime 12136219 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(89,1),(22727,1)]) (by decide) (more c6 (more c12 (more c50 (more c87 none)))) rfl

set_option maxRecDepth 20000 in
theorem c89 : Nat.Prime 52549828271 :=
  checked (a:=13) (fs:=[(2,1),(5,1),(433,1),(12136219,1)]) (by decide) (more c6 (more c7 (more c69 (more c88 none)))) rfl

theorem c90 : Nat.Prime 239 := by decide

set_option maxRecDepth 20000 in
theorem c91 : Nat.Prime 1913 :=
  checked (a:=3) (fs:=[(2,3),(239,1)]) (by decide) (more c6 (more c90 none)) rfl

set_option maxRecDepth 20000 in
theorem c92 : Nat.Prime 221909 :=
  checked (a:=2) (fs:=[(2,2),(29,1),(1913,1)]) (by decide) (more c6 (more c0 (more c91 none))) rfl

set_option maxRecDepth 20000 in
theorem c93 : Nat.Prime 29291989 :=
  checked (a:=6) (fs:=[(2,2),(3,1),(11,1),(221909,1)]) (by decide) (more c6 (more c12 (more c13 (more c92 none)))) rfl

set_option maxRecDepth 20000 in
theorem c94 : Nat.Prime 17516609423 :=
  checked (a:=5) (fs:=[(2,1),(13,1),(23,1),(29291989,1)]) (by decide) (more c6 (more c26 (more c35 (more c93 none)))) rfl

set_option maxRecDepth 20000 in
theorem c95 : Nat.Prime 105099656539 :=
  checked (a:=11) (fs:=[(2,1),(3,1),(17516609423,1)]) (by decide) (more c6 (more c12 (more c94 none))) rfl

set_option maxRecDepth 20000 in
theorem c96 : Nat.Prime 26203 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(11,1),(397,1)]) (by decide) (more c6 (more c12 (more c13 (more c4 none)))) rfl

theorem c97 : Nat.Prime 733 := by decide

set_option maxRecDepth 20000 in
theorem c98 : Nat.Prime 2005489 :=
  checked (a:=7) (fs:=[(2,4),(3,2),(19,1),(733,1)]) (by decide) (more c6 (more c12 (more c14 (more c97 none)))) rfl

set_option maxRecDepth 20000 in
theorem c99 : Nat.Prime 210199313069 :=
  checked (a:=2) (fs:=[(2,2),(26203,1),(2005489,1)]) (by decide) (more c6 (more c96 (more c98 none))) rfl

set_option maxRecDepth 20000 in
theorem c100 : Nat.Prime 420398626129 :=
  checked (a:=7) (fs:=[(2,4),(3,1),(13,1),(23,1),(29291989,1)]) (by decide) (more c6 (more c12 (more c26 (more c35 (more c93 none))))) rfl

set_option maxRecDepth 20000 in
theorem c101 : Nat.Prime 2251 :=
  checked (a:=7) (fs:=[(2,1),(3,2),(5,3)]) (by decide) (more c6 (more c12 (more c7 none))) rfl

set_option maxRecDepth 20000 in
theorem c102 : Nat.Prime 9829 :=
  checked (a:=10) (fs:=[(2,2),(3,3),(7,1),(13,1)]) (by decide) (more c6 (more c12 (more c10 (more c26 none)))) rfl

set_option maxRecDepth 20000 in
theorem c103 : Nat.Prime 19001 :=
  checked (a:=3) (fs:=[(2,3),(5,3),(19,1)]) (by decide) (more c6 (more c7 (more c14 none))) rfl

set_option maxRecDepth 20000 in
theorem c104 : Nat.Prime 840797252159 :=
  checked (a:=7) (fs:=[(2,1),(2251,1),(9829,1),(19001,1)]) (by decide) (more c6 (more c101 (more c102 (more c103 none)))) rfl

set_option maxRecDepth 20000 in
theorem c105 : Nat.Prime 447701 :=
  checked (a:=2) (fs:=[(2,2),(5,2),(11,2),(37,1)]) (by decide) (more c6 (more c7 (more c13 (more c23 none)))) rfl

theorem c106 : Nat.Prime 271 := by decide

set_option maxRecDepth 20000 in
theorem c107 : Nat.Prime 626011 :=
  checked (a:=15) (fs:=[(2,1),(3,1),(5,1),(7,1),(11,1),(271,1)]) (by decide) (more c6 (more c12 (more c7 (more c10 (more c13 (more c106 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c108 : Nat.Prime 1681594504267 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(447701,1),(626011,1)]) (by decide) (more c6 (more c12 (more c105 (more c107 none)))) rfl

theorem c109 : Nat.Prime 383 := by decide

theorem c110 : Nat.Prime 367 := by decide

set_option maxRecDepth 20000 in
theorem c111 : Nat.Prime 190895051 :=
  checked (a:=2) (fs:=[(2,1),(5,2),(101,1),(103,1),(367,1)]) (by decide) (more c6 (more c7 (more c51 (more c2 (more c110 none))))) rfl

set_option maxRecDepth 20000 in
theorem c112 : Nat.Prime 3363189008519 :=
  checked (a:=7) (fs:=[(2,1),(23,1),(383,1),(190895051,1)]) (by decide) (more c6 (more c35 (more c109 (more c111 none)))) rfl

theorem c113 : Nat.Prime 307 := by decide

theorem c114 : Nat.Prime 409 := by decide

set_option maxRecDepth 20000 in
theorem c115 : Nat.Prime 1069 :=
  checked (a:=6) (fs:=[(2,2),(3,1),(89,1)]) (by decide) (more c6 (more c12 (more c50 none))) rfl

set_option maxRecDepth 20000 in
theorem c116 : Nat.Prime 2976097 :=
  checked (a:=5) (fs:=[(2,5),(3,1),(29,1),(1069,1)]) (by decide) (more c6 (more c12 (more c0 (more c115 none)))) rfl

set_option maxRecDepth 20000 in
theorem c117 : Nat.Prime 6726378016999 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(307,1),(409,1),(2976097,1)]) (by decide) (more c6 (more c12 (more c113 (more c114 (more c116 none))))) rfl

theorem c118 : Nat.Prime 311 := by decide

theorem c119 : Nat.Prime 541 := by decide

theorem c120 : Nat.Prime 659 := by decide

set_option maxRecDepth 20000 in
theorem c121 : Nat.Prime 1103 :=
  checked (a:=5) (fs:=[(2,1),(19,1),(29,1)]) (by decide) (more c6 (more c14 (more c0 none))) rfl

set_option maxRecDepth 20000 in
theorem c122 : Nat.Prime 13452756033971 :=
  checked (a:=2) (fs:=[(2,1),(5,1),(11,1),(311,1),(541,1),(659,1),(1103,1)]) (by decide) (more c6 (more c7 (more c13 (more c118 (more c119 (more c120 (more c121 none))))))) rfl

theorem c123 : Nat.Prime 797 := by decide

set_option maxRecDepth 20000 in
theorem c124 : Nat.Prime 253447 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(53,1),(797,1)]) (by decide) (more c6 (more c12 (more c1 (more c123 none)))) rfl

set_option maxRecDepth 20000 in
theorem c125 : Nat.Prime 95296073 :=
  checked (a:=3) (fs:=[(2,3),(47,1),(253447,1)]) (by decide) (more c6 (more c82 (more c124 none))) rfl

set_option maxRecDepth 20000 in
theorem c126 : Nat.Prime 19440398893 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(17,1),(95296073,1)]) (by decide) (more c6 (more c12 (more c57 (more c125 none)))) rfl

set_option maxRecDepth 20000 in
theorem c127 : Nat.Prime 26905512067913 :=
  checked (a:=3) (fs:=[(2,3),(173,1),(19440398893,1)]) (by decide) (more c6 (more c33 (more c126 none))) rfl

theorem c128 : Nat.Prime 167 := by decide

theorem c129 : Nat.Prime 503 := by decide

theorem c130 : Nat.Prime 439 := by decide

set_option maxRecDepth 20000 in
theorem c131 : Nat.Prime 1559 :=
  checked (a:=19) (fs:=[(2,1),(19,1),(41,1)]) (by decide) (more c6 (more c14 (more c80 none))) rfl

set_option maxRecDepth 20000 in
theorem c132 : Nat.Prime 1368803 :=
  checked (a:=2) (fs:=[(2,1),(439,1),(1559,1)]) (by decide) (more c6 (more c130 (more c131 none))) rfl

set_option maxRecDepth 20000 in
theorem c133 : Nat.Prime 2989501340879 :=
  checked (a:=7) (fs:=[(2,1),(13,1),(167,1),(503,1),(1368803,1)]) (by decide) (more c6 (more c26 (more c128 (more c129 (more c132 none))))) rfl

set_option maxRecDepth 20000 in
theorem c134 : Nat.Prime 53811024135823 :=
  checked (a:=5) (fs:=[(2,1),(3,2),(2989501340879,1)]) (by decide) (more c6 (more c12 (more c133 none))) rfl

theorem c135 : Nat.Prime 443 := by decide

theorem c136 : Nat.Prime 641 := by decide

set_option maxRecDepth 20000 in
theorem c137 : Nat.Prime 12821 :=
  checked (a:=2) (fs:=[(2,2),(5,1),(641,1)]) (by decide) (more c6 (more c7 (more c136 none))) rfl

set_option maxRecDepth 20000 in
theorem c138 : Nat.Prime 25643 :=
  checked (a:=2) (fs:=[(2,1),(12821,1)]) (by decide) (more c6 (more c137 none)) rfl

set_option maxRecDepth 20000 in
theorem c139 : Nat.Prime 359003 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(25643,1)]) (by decide) (more c6 (more c10 (more c138 none))) rfl

set_option maxRecDepth 20000 in
theorem c140 : Nat.Prime 718007 :=
  checked (a:=5) (fs:=[(2,1),(359003,1)]) (by decide) (more c6 (more c139 none)) rfl

set_option maxRecDepth 20000 in
theorem c141 : Nat.Prime 4308043 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(718007,1)]) (by decide) (more c6 (more c12 (more c140 none))) rfl

set_option maxRecDepth 20000 in
theorem c142 : Nat.Prime 8676398603 :=
  checked (a:=2) (fs:=[(2,1),(19,1),(53,1),(4308043,1)]) (by decide) (more c6 (more c14 (more c1 (more c141 none)))) rfl

set_option maxRecDepth 20000 in
theorem c143 : Nat.Prime 107622048271613 :=
  checked (a:=2) (fs:=[(2,2),(7,1),(443,1),(8676398603,1)]) (by decide) (more c6 (more c10 (more c135 (more c142 none)))) rfl

set_option maxRecDepth 20000 in
theorem c144 : Nat.Prime 1597 :=
  checked (a:=11) (fs:=[(2,2),(3,1),(7,1),(19,1)]) (by decide) (more c6 (more c12 (more c10 (more c14 none)))) rfl

theorem c145 : Nat.Prime 67 := by decide

set_option maxRecDepth 20000 in
theorem c146 : Nat.Prime 4691 :=
  checked (a:=2) (fs:=[(2,1),(5,1),(7,1),(67,1)]) (by decide) (more c6 (more c7 (more c10 (more c145 none)))) rfl

set_option maxRecDepth 20000 in
theorem c147 : Nat.Prime 3986001787837 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(101,1),(439,1),(1597,1),(4691,1)]) (by decide) (more c6 (more c12 (more c51 (more c130 (more c144 (more c146 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c148 : Nat.Prime 215244096543199 :=
  checked (a:=6) (fs:=[(2,1),(3,3),(3986001787837,1)]) (by decide) (more c6 (more c12 (more c147 none))) rfl

theorem c149 : Nat.Prime 761 := by decide

set_option maxRecDepth 20000 in
theorem c150 : Nat.Prime 1523 :=
  checked (a:=2) (fs:=[(2,1),(761,1)]) (by decide) (more c6 (more c149 none)) rfl

set_option maxRecDepth 20000 in
theorem c151 : Nat.Prime 3739 :=
  checked (a:=7) (fs:=[(2,1),(3,1),(7,1),(89,1)]) (by decide) (more c6 (more c12 (more c10 (more c50 none)))) rfl

set_option maxRecDepth 20000 in
theorem c152 : Nat.Prime 2617301 :=
  checked (a:=2) (fs:=[(2,2),(5,2),(7,1),(3739,1)]) (by decide) (more c6 (more c7 (more c10 (more c151 none)))) rfl

set_option maxRecDepth 20000 in
theorem c153 : Nat.Prime 30749156649023 :=
  checked (a:=7) (fs:=[(2,1),(7,1),(19,1),(29,1),(1523,1),(2617301,1)]) (by decide) (more c6 (more c10 (more c14 (more c0 (more c150 (more c152 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c154 : Nat.Prime 430488193086323 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(30749156649023,1)]) (by decide) (more c6 (more c10 (more c153 none))) rfl

theorem c155 : Nat.Prime 499 := by decide

theorem c156 : Nat.Prime 179 := by decide

set_option maxRecDepth 20000 in
theorem c157 : Nat.Prime 2381 :=
  checked (a:=3) (fs:=[(2,2),(5,1),(7,1),(17,1)]) (by decide) (more c6 (more c7 (more c10 (more c57 none)))) rfl

set_option maxRecDepth 20000 in
theorem c158 : Nat.Prime 316239659 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(53,1),(179,1),(2381,1)]) (by decide) (more c6 (more c10 (more c1 (more c156 (more c157 none))))) rfl

set_option maxRecDepth 20000 in
theorem c159 : Nat.Prime 9783822570143 :=
  checked (a:=5) (fs:=[(2,1),(31,1),(499,1),(316239659,1)]) (by decide) (more c6 (more c42 (more c155 (more c158 none)))) rfl

set_option maxRecDepth 20000 in
theorem c160 : Nat.Prime 19567645140287 :=
  checked (a:=5) (fs:=[(2,1),(9783822570143,1)]) (by decide) (more c6 (more c159 none)) rfl

set_option maxRecDepth 20000 in
theorem c161 : Nat.Prime 860976386172629 :=
  checked (a:=2) (fs:=[(2,2),(11,1),(19567645140287,1)]) (by decide) (more c6 (more c13 (more c160 none))) rfl

set_option maxRecDepth 20000 in
theorem c162 : Nat.Prime 6073 :=
  checked (a:=10) (fs:=[(2,3),(3,1),(11,1),(23,1)]) (by decide) (more c6 (more c12 (more c13 (more c35 none)))) rfl

set_option maxRecDepth 20000 in
theorem c163 : Nat.Prime 2237 :=
  checked (a:=2) (fs:=[(2,2),(13,1),(43,1)]) (by decide) (more c6 (more c26 (more c24 none))) rfl

theorem c164 : Nat.Prime 773 := by decide

set_option maxRecDepth 20000 in
theorem c165 : Nat.Prime 32467 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(7,1),(773,1)]) (by decide) (more c6 (more c12 (more c10 (more c164 none)))) rfl

set_option maxRecDepth 20000 in
theorem c166 : Nat.Prime 581029433 :=
  checked (a:=3) (fs:=[(2,3),(2237,1),(32467,1)]) (by decide) (more c6 (more c163 (more c165 none))) rfl

set_option maxRecDepth 20000 in
theorem c167 : Nat.Prime 1721952772345193 :=
  checked (a:=3) (fs:=[(2,3),(61,1),(6073,1),(581029433,1)]) (by decide) (more c6 (more c54 (more c162 (more c166 none)))) rfl

set_option maxRecDepth 20000 in
theorem c168 : Nat.Prime 25219 :=
  checked (a:=2) (fs:=[(2,1),(3,3),(467,1)]) (by decide) (more c6 (more c12 (more c67 none))) rfl

theorem c169 : Nat.Prime 487 := by decide

set_option maxRecDepth 20000 in
theorem c170 : Nat.Prime 2585971 :=
  checked (a:=2) (fs:=[(2,1),(3,2),(5,1),(59,1),(487,1)]) (by decide) (more c6 (more c12 (more c7 (more c61 (more c169 none))))) rfl

set_option maxRecDepth 20000 in
theorem c171 : Nat.Prime 1826036874173 :=
  checked (a:=2) (fs:=[(2,2),(7,1),(25219,1),(2585971,1)]) (by decide) (more c6 (more c10 (more c168 (more c170 none)))) rfl

set_option maxRecDepth 20000 in
theorem c172 : Nat.Prime 3443905544690279 :=
  checked (a:=7) (fs:=[(2,1),(23,1),(41,1),(1826036874173,1)]) (by decide) (more c6 (more c35 (more c80 (more c171 none)))) rfl

theorem c173 : Nat.Prime 109 := by decide

set_option maxRecDepth 20000 in
theorem c174 : Nat.Prime 3271 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(5,1),(109,1)]) (by decide) (more c6 (more c12 (more c7 (more c173 none)))) rfl

set_option maxRecDepth 20000 in
theorem c175 : Nat.Prime 3631 :=
  checked (a:=15) (fs:=[(2,1),(3,1),(5,1),(11,2)]) (by decide) (more c6 (more c12 (more c7 (more c13 none)))) rfl

theorem c176 : Nat.Prime 373 := by decide

set_option maxRecDepth 20000 in
theorem c177 : Nat.Prime 48327373 :=
  checked (a:=2) (fs:=[(2,2),(3,2),(59,1),(61,1),(373,1)]) (by decide) (more c6 (more c12 (more c61 (more c54 (more c176 none))))) rfl

set_option maxRecDepth 20000 in
theorem c178 : Nat.Prime 6887811089380477 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(3271,1),(3631,1),(48327373,1)]) (by decide) (more c6 (more c12 (more c174 (more c175 (more c177 none))))) rfl

set_option maxRecDepth 20000 in
theorem c179 : Nat.Prime 13913 :=
  checked (a:=3) (fs:=[(2,3),(37,1),(47,1)]) (by decide) (more c6 (more c23 (more c82 none))) rfl

set_option maxRecDepth 20000 in
theorem c180 : Nat.Prime 1153 :=
  checked (a:=5) (fs:=[(2,7),(3,2)]) (by decide) (more c6 (more c12 none)) rfl

set_option maxRecDepth 20000 in
theorem c181 : Nat.Prime 567949 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(19,1),(47,1),(53,1)]) (by decide) (more c6 (more c12 (more c14 (more c82 (more c1 none))))) rfl

set_option maxRecDepth 20000 in
theorem c182 : Nat.Prime 2619380789 :=
  checked (a:=2) (fs:=[(2,2),(1153,1),(567949,1)]) (by decide) (more c6 (more c180 (more c181 none))) rfl

set_option maxRecDepth 20000 in
theorem c183 : Nat.Prime 13775622178760947 :=
  checked (a:=2) (fs:=[(2,1),(3,3),(7,1),(13913,1),(2619380789,1)]) (by decide) (more c6 (more c12 (more c10 (more c179 (more c182 none))))) rfl

set_option maxRecDepth 20000 in
theorem c184 : Nat.Prime 27551244357521893 :=
  checked (a:=5) (fs:=[(2,2),(3,3),(7,1),(13913,1),(2619380789,1)]) (by decide) (more c6 (more c12 (more c10 (more c179 (more c182 none))))) rfl

theorem c185 : Nat.Prime 631 := by decide

set_option maxRecDepth 20000 in
theorem c186 : Nat.Prime 6311 :=
  checked (a:=7) (fs:=[(2,1),(5,1),(631,1)]) (by decide) (more c6 (more c7 (more c185 none))) rfl

set_option maxRecDepth 20000 in
theorem c187 : Nat.Prime 1375799 :=
  checked (a:=17) (fs:=[(2,1),(109,1),(6311,1)]) (by decide) (more c6 (more c173 (more c186 none))) rfl

set_option maxRecDepth 20000 in
theorem c188 : Nat.Prime 1163 :=
  checked (a:=5) (fs:=[(2,1),(7,1),(83,1)]) (by decide) (more c6 (more c10 (more c36 none))) rfl

set_option maxRecDepth 20000 in
theorem c189 : Nat.Prime 14947 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(47,1),(53,1)]) (by decide) (more c6 (more c12 (more c82 (more c1 none)))) rfl

set_option maxRecDepth 20000 in
theorem c190 : Nat.Prime 556267553 :=
  checked (a:=3) (fs:=[(2,5),(1163,1),(14947,1)]) (by decide) (more c6 (more c188 (more c189 none))) rfl

set_option maxRecDepth 20000 in
theorem c191 : Nat.Prime 6675210637 :=
  checked (a:=6) (fs:=[(2,2),(3,1),(556267553,1)]) (by decide) (more c6 (more c12 (more c190 none))) rfl

set_option maxRecDepth 20000 in
theorem c192 : Nat.Prime 55102488715043779 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(1375799,1),(6675210637,1)]) (by decide) (more c6 (more c12 (more c187 (more c191 none)))) rfl

theorem c193 : Nat.Prime 823 := by decide

set_option maxRecDepth 20000 in
theorem c194 : Nat.Prime 44089 :=
  checked (a:=13) (fs:=[(2,3),(3,1),(11,1),(167,1)]) (by decide) (more c6 (more c12 (more c13 (more c128 none)))) rfl

set_option maxRecDepth 20000 in
theorem c195 : Nat.Prime 5531 :=
  checked (a:=10) (fs:=[(2,1),(5,1),(7,1),(79,1)]) (by decide) (more c6 (more c7 (more c10 (more c62 none)))) rfl

set_option maxRecDepth 20000 in
theorem c196 : Nat.Prime 3163733 :=
  checked (a:=2) (fs:=[(2,2),(11,1),(13,1),(5531,1)]) (by decide) (more c6 (more c13 (more c26 (more c195 none)))) rfl

set_option maxRecDepth 20000 in
theorem c197 : Nat.Prime 6327467 :=
  checked (a:=2) (fs:=[(2,1),(3163733,1)]) (by decide) (more c6 (more c196 none)) rfl

set_option maxRecDepth 20000 in
theorem c198 : Nat.Prime 110204977430087521 :=
  checked (a:=13) (fs:=[(2,5),(3,1),(5,1),(823,1),(44089,1),(6327467,1)]) (by decide) (more c6 (more c12 (more c7 (more c193 (more c194 (more c197 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c199 : Nat.Prime 3187 :=
  checked (a:=2) (fs:=[(2,1),(3,3),(59,1)]) (by decide) (more c6 (more c12 (more c61 none))) rfl

theorem c200 : Nat.Prime 151 := by decide

set_option maxRecDepth 20000 in
theorem c201 : Nat.Prime 84923609 :=
  checked (a:=3) (fs:=[(2,3),(7,1),(11,2),(83,1),(151,1)]) (by decide) (more c6 (more c10 (more c13 (more c36 (more c200 none))))) rfl

set_option maxRecDepth 20000 in
theorem c202 : Nat.Prime 6482645731181617 :=
  checked (a:=5) (fs:=[(2,4),(3,1),(499,1),(3187,1),(84923609,1)]) (by decide) (more c6 (more c12 (more c155 (more c199 (more c201 none))))) rfl

set_option maxRecDepth 20000 in
theorem c203 : Nat.Prime 220409954860174979 :=
  checked (a:=2) (fs:=[(2,1),(17,1),(6482645731181617,1)]) (by decide) (more c6 (more c57 (more c202 none))) rfl

set_option maxRecDepth 20000 in
theorem c204 : Nat.Prime 694201 :=
  checked (a:=11) (fs:=[(2,3),(3,1),(5,2),(13,1),(89,1)]) (by decide) (more c6 (more c12 (more c7 (more c26 (more c50 none))))) rfl

theorem c205 : Nat.Prime 491 := by decide

set_option maxRecDepth 20000 in
theorem c206 : Nat.Prime 20047 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(13,1),(257,1)]) (by decide) (more c6 (more c12 (more c26 (more c27 none)))) rfl

set_option maxRecDepth 20000 in
theorem c207 : Nat.Prime 120283 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(20047,1)]) (by decide) (more c6 (more c12 (more c206 none))) rfl

set_option maxRecDepth 20000 in
theorem c208 : Nat.Prime 481133 :=
  checked (a:=2) (fs:=[(2,2),(120283,1)]) (by decide) (more c6 (more c207 none)) rfl

set_option maxRecDepth 20000 in
theorem c209 : Nat.Prime 6735863 :=
  checked (a:=5) (fs:=[(2,1),(7,1),(481133,1)]) (by decide) (more c6 (more c10 (more c208 none))) rfl

set_option maxRecDepth 20000 in
theorem c210 : Nat.Prime 79375409593 :=
  checked (a:=5) (fs:=[(2,3),(3,1),(491,1),(6735863,1)]) (by decide) (more c6 (more c12 (more c205 (more c209 none)))) rfl

set_option maxRecDepth 20000 in
theorem c211 : Nat.Prime 317501638373 :=
  checked (a:=2) (fs:=[(2,2),(79375409593,1)]) (by decide) (more c6 (more c210 none)) rfl

set_option maxRecDepth 20000 in
theorem c212 : Nat.Prime 440819909720349947 :=
  checked (a:=2) (fs:=[(2,1),(694201,1),(317501638373,1)]) (by decide) (more c6 (more c204 (more c211 none))) rfl

theorem c213 : Nat.Prime 137 := by decide

set_option maxRecDepth 20000 in
theorem c214 : Nat.Prime 9043 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(11,1),(137,1)]) (by decide) (more c6 (more c12 (more c13 (more c213 none)))) rfl

theorem c215 : Nat.Prime 163 := by decide

set_option maxRecDepth 20000 in
theorem c216 : Nat.Prime 677647 :=
  checked (a:=3) (fs:=[(2,1),(3,4),(47,1),(89,1)]) (by decide) (more c6 (more c12 (more c82 (more c50 none)))) rfl

set_option maxRecDepth 20000 in
theorem c217 : Nat.Prime 1988216299 :=
  checked (a:=2) (fs:=[(2,1),(3,2),(163,1),(677647,1)]) (by decide) (more c6 (more c12 (more c215 (more c216 none)))) rfl

set_option maxRecDepth 20000 in
theorem c218 : Nat.Prime 881639819440699853 :=
  checked (a:=2) (fs:=[(2,2),(13,1),(23,1),(41,1),(9043,1),(1988216299,1)]) (by decide) (more c6 (more c26 (more c35 (more c80 (more c214 (more c217 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c219 : Nat.Prime 6763 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(7,2),(23,1)]) (by decide) (more c6 (more c12 (more c10 (more c35 none)))) rfl

set_option maxRecDepth 20000 in
theorem c220 : Nat.Prime 689827 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(17,1),(6763,1)]) (by decide) (more c6 (more c12 (more c57 (more c219 none)))) rfl

theorem c221 : Nat.Prime 127 := by decide

set_option maxRecDepth 20000 in
theorem c222 : Nat.Prime 81425797 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(23,2),(101,1),(127,1)]) (by decide) (more c6 (more c12 (more c35 (more c51 (more c221 none))))) rfl

set_option maxRecDepth 20000 in
theorem c223 : Nat.Prime 36734992476695827 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(109,1),(689827,1),(81425797,1)]) (by decide) (more c6 (more c12 (more c173 (more c220 (more c222 none))))) rfl

set_option maxRecDepth 20000 in
theorem c224 : Nat.Prime 1763279638881399697 :=
  checked (a:=5) (fs:=[(2,4),(3,1),(36734992476695827,1)]) (by decide) (more c6 (more c12 (more c223 none))) rfl

theorem c225 : Nat.Prime 977 := by decide

theorem c226 : Nat.Prime 263 := by decide

set_option maxRecDepth 20000 in
theorem c227 : Nat.Prime 3673 :=
  checked (a:=5) (fs:=[(2,3),(3,3),(17,1)]) (by decide) (more c6 (more c12 (more c57 none))) rfl

set_option maxRecDepth 20000 in
theorem c228 : Nat.Prime 3893381 :=
  checked (a:=3) (fs:=[(2,2),(5,1),(53,1),(3673,1)]) (by decide) (more c6 (more c7 (more c1 (more c227 none)))) rfl

set_option maxRecDepth 20000 in
theorem c229 : Nat.Prime 7786763 :=
  checked (a:=2) (fs:=[(2,1),(3893381,1)]) (by decide) (more c6 (more c228 none)) rfl

set_option maxRecDepth 20000 in
theorem c230 : Nat.Prime 46720579 :=
  checked (a:=10) (fs:=[(2,1),(3,1),(7786763,1)]) (by decide) (more c6 (more c12 (more c229 none))) rfl

set_option maxRecDepth 20000 in
theorem c231 : Nat.Prime 1588499687 :=
  checked (a:=5) (fs:=[(2,1),(17,1),(46720579,1)]) (by decide) (more c6 (more c57 (more c230 none))) rfl

set_option maxRecDepth 20000 in
theorem c232 : Nat.Prime 6684406682897 :=
  checked (a:=3) (fs:=[(2,4),(263,1),(1588499687,1)]) (by decide) (more c6 (more c226 (more c231 none))) rfl

set_option maxRecDepth 20000 in
theorem c233 : Nat.Prime 3526559277762799261 :=
  checked (a:=2) (fs:=[(2,2),(3,3),(5,1),(977,1),(6684406682897,1)]) (by decide) (more c6 (more c12 (more c7 (more c225 (more c232 none))))) rfl

set_option maxRecDepth 20000 in
theorem c234 : Nat.Prime 177409 :=
  checked (a:=17) (fs:=[(2,8),(3,2),(7,1),(11,1)]) (by decide) (more c6 (more c12 (more c10 (more c13 none)))) rfl

theorem c235 : Nat.Prime 647 := by decide

set_option maxRecDepth 20000 in
theorem c236 : Nat.Prime 9059 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(647,1)]) (by decide) (more c6 (more c10 (more c235 none))) rfl

theorem c237 : Nat.Prime 379 := by decide

theorem c238 : Nat.Prime 919 := by decide

set_option maxRecDepth 20000 in
theorem c239 : Nat.Prime 43885927 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(7,1),(379,1),(919,1)]) (by decide) (more c6 (more c12 (more c10 (more c237 (more c238 none))))) rfl

set_option maxRecDepth 20000 in
theorem c240 : Nat.Prime 19878130634651 :=
  checked (a:=2) (fs:=[(2,1),(5,2),(9059,1),(43885927,1)]) (by decide) (more c6 (more c7 (more c236 (more c239 none)))) rfl

set_option maxRecDepth 20000 in
theorem c241 : Nat.Prime 7053118555525598519 :=
  checked (a:=13) (fs:=[(2,1),(177409,1),(19878130634651,1)]) (by decide) (more c6 (more c234 (more c240 none))) rfl

theorem c242 : Nat.Prime 131 := by decide

set_option maxRecDepth 20000 in
theorem c243 : Nat.Prime 8467 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(17,1),(83,1)]) (by decide) (more c6 (more c12 (more c57 (more c36 none)))) rfl

set_option maxRecDepth 20000 in
theorem c244 : Nat.Prime 2069 :=
  checked (a:=2) (fs:=[(2,2),(11,1),(47,1)]) (by decide) (more c6 (more c13 (more c82 none))) rfl

set_option maxRecDepth 20000 in
theorem c245 : Nat.Prime 1713133 :=
  checked (a:=2) (fs:=[(2,2),(3,2),(23,1),(2069,1)]) (by decide) (more c6 (more c12 (more c35 (more c244 none)))) rfl

set_option maxRecDepth 20000 in
theorem c246 : Nat.Prime 8267905353271 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(5,1),(19,1),(8467,1),(1713133,1)]) (by decide) (more c6 (more c12 (more c7 (more c14 (more c243 (more c245 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c247 : Nat.Prime 7053118555525598513 :=
  checked (a:=3) (fs:=[(2,4),(11,1),(37,1),(131,1),(8267905353271,1)]) (by decide) (more c6 (more c13 (more c23 (more c242 (more c246 none))))) rfl

set_option maxRecDepth 20000 in
theorem c248 : Nat.Prime 14106237111051197027 :=
  checked (a:=2) (fs:=[(2,1),(7053118555525598513,1)]) (by decide) (more c6 (more c247 none)) rfl

set_option maxRecDepth 20000 in
theorem c249 : Nat.Prime 17011 :=
  checked (a:=2) (fs:=[(2,1),(3,5),(5,1),(7,1)]) (by decide) (more c6 (more c12 (more c7 (more c10 none)))) rfl

theorem c250 : Nat.Prime 479 := by decide

set_option maxRecDepth 20000 in
theorem c251 : Nat.Prime 22993 :=
  checked (a:=5) (fs:=[(2,4),(3,1),(479,1)]) (by decide) (more c6 (more c12 (more c250 none))) rfl

set_option maxRecDepth 20000 in
theorem c252 : Nat.Prime 21121231843 :=
  checked (a:=2) (fs:=[(2,1),(3,3),(17011,1),(22993,1)]) (by decide) (more c6 (more c12 (more c249 (more c251 none)))) rfl

set_option maxRecDepth 20000 in
theorem c253 : Nat.Prime 211212318431 :=
  checked (a:=7) (fs:=[(2,1),(5,1),(21121231843,1)]) (by decide) (more c6 (more c7 (more c252 none))) rfl

set_option maxRecDepth 20000 in
theorem c254 : Nat.Prime 28212474222102394001 :=
  checked (a:=3) (fs:=[(2,4),(5,3),(7,2),(29,1),(47,1),(211212318431,1)]) (by decide) (more c6 (more c7 (more c10 (more c0 (more c82 (more c253 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c255 : Nat.Prime 52321 :=
  checked (a:=17) (fs:=[(2,5),(3,1),(5,1),(109,1)]) (by decide) (more c6 (more c12 (more c7 (more c173 none)))) rfl

set_option maxRecDepth 20000 in
theorem c256 : Nat.Prime 2389 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(199,1)]) (by decide) (more c6 (more c12 (more c3 none))) rfl

theorem c257 : Nat.Prime 293 := by decide

set_option maxRecDepth 20000 in
theorem c258 : Nat.Prime 7753 :=
  checked (a:=10) (fs:=[(2,3),(3,1),(17,1),(19,1)]) (by decide) (more c6 (more c12 (more c57 (more c14 none)))) rfl

set_option maxRecDepth 20000 in
theorem c259 : Nat.Prime 181730321 :=
  checked (a:=6) (fs:=[(2,4),(5,1),(293,1),(7753,1)]) (by decide) (more c6 (more c7 (more c257 (more c258 none)))) rfl

set_option maxRecDepth 20000 in
theorem c260 : Nat.Prime 868307473739 :=
  checked (a:=2) (fs:=[(2,1),(2389,1),(181730321,1)]) (by decide) (more c6 (more c256 (more c259 none))) rfl

set_option maxRecDepth 20000 in
theorem c261 : Nat.Prime 56424948444204787999 :=
  checked (a:=6) (fs:=[(2,1),(3,3),(23,1),(52321,1),(868307473739,1)]) (by decide) (more c6 (more c12 (more c35 (more c255 (more c260 none))))) rfl

set_option maxRecDepth 20000 in
theorem c262 : Nat.Prime 112849896888409575997 :=
  checked (a:=2) (fs:=[(2,2),(3,3),(23,1),(52321,1),(868307473739,1)]) (by decide) (more c6 (more c12 (more c35 (more c255 (more c260 none))))) rfl

set_option maxRecDepth 20000 in
theorem c263 : Nat.Prime 9739 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(541,1)]) (by decide) (more c6 (more c12 (more c119 none))) rfl

set_option maxRecDepth 20000 in
theorem c264 : Nat.Prime 1621 :=
  checked (a:=2) (fs:=[(2,2),(3,4),(5,1)]) (by decide) (more c6 (more c12 (more c7 none))) rfl

set_option maxRecDepth 20000 in
theorem c265 : Nat.Prime 3019 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(503,1)]) (by decide) (more c6 (more c12 (more c129 none))) rfl

set_option maxRecDepth 20000 in
theorem c266 : Nat.Prime 4783 :=
  checked (a:=6) (fs:=[(2,1),(3,1),(797,1)]) (by decide) (more c6 (more c12 (more c123 none))) rfl

set_option maxRecDepth 20000 in
theorem c267 : Nat.Prime 3745126498721 :=
  checked (a:=3) (fs:=[(2,5),(5,1),(1621,1),(3019,1),(4783,1)]) (by decide) (more c6 (more c7 (more c264 (more c265 (more c266 none))))) rfl

set_option maxRecDepth 20000 in
theorem c268 : Nat.Prime 225699793776819151973 :=
  checked (a:=2) (fs:=[(2,2),(7,1),(13,1),(17,1),(9739,1),(3745126498721,1)]) (by decide) (more c6 (more c10 (more c26 (more c57 (more c263 (more c267 none)))))) rfl

theorem c269 : Nat.Prime 887 := by decide

theorem c270 : Nat.Prime 509 := by decide

set_option maxRecDepth 20000 in
theorem c271 : Nat.Prime 773681 :=
  checked (a:=3) (fs:=[(2,4),(5,1),(19,1),(509,1)]) (by decide) (more c6 (more c7 (more c14 (more c270 none)))) rfl

set_option maxRecDepth 20000 in
theorem c272 : Nat.Prime 702725168129 :=
  checked (a:=3) (fs:=[(2,10),(887,1),(773681,1)]) (by decide) (more c6 (more c269 (more c271 none))) rfl

set_option maxRecDepth 20000 in
theorem c273 : Nat.Prime 79192910097129527 :=
  checked (a:=5) (fs:=[(2,1),(29,2),(67,1),(702725168129,1)]) (by decide) (more c6 (more c0 (more c145 (more c272 none)))) rfl

set_option maxRecDepth 20000 in
theorem c274 : Nat.Prime 451399587553638303901 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(5,2),(19,1),(79192910097129527,1)]) (by decide) (more c6 (more c12 (more c7 (more c14 (more c273 none))))) rfl

theorem c275 : Nat.Prime 71 := by decide

theorem c276 : Nat.Prime 181 := by decide

set_option maxRecDepth 20000 in
theorem c277 : Nat.Prime 19121 :=
  checked (a:=6) (fs:=[(2,4),(5,1),(239,1)]) (by decide) (more c6 (more c7 (more c90 none))) rfl

set_option maxRecDepth 20000 in
theorem c278 : Nat.Prime 97547 :=
  checked (a:=2) (fs:=[(2,1),(17,1),(19,1),(151,1)]) (by decide) (more c6 (more c57 (more c14 (more c200 none)))) rfl

set_option maxRecDepth 20000 in
theorem c279 : Nat.Prime 1365659 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(97547,1)]) (by decide) (more c6 (more c10 (more c278 none))) rfl

set_option maxRecDepth 20000 in
theorem c280 : Nat.Prime 229627366897 :=
  checked (a:=5) (fs:=[(2,4),(3,1),(31,1),(113,1),(1365659,1)]) (by decide) (more c6 (more c12 (more c42 (more c76 (more c279 none))))) rfl

set_option maxRecDepth 20000 in
theorem c281 : Nat.Prime 902799175107276607793 :=
  checked (a:=3) (fs:=[(2,4),(71,1),(181,1),(19121,1),(229627366897,1)]) (by decide) (more c6 (more c275 (more c276 (more c277 (more c280 none))))) rfl

theorem c282 : Nat.Prime 149 := by decide

set_option maxRecDepth 20000 in
theorem c283 : Nat.Prime 20563 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(23,1),(149,1)]) (by decide) (more c6 (more c12 (more c35 (more c282 none)))) rfl

set_option maxRecDepth 20000 in
theorem c284 : Nat.Prime 20369 :=
  checked (a:=3) (fs:=[(2,4),(19,1),(67,1)]) (by decide) (more c6 (more c14 (more c145 none))) rfl

set_option maxRecDepth 20000 in
theorem c285 : Nat.Prime 855499 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(7,1),(20369,1)]) (by decide) (more c6 (more c12 (more c10 (more c284 none)))) rfl

theorem c286 : Nat.Prime 947 := by decide

set_option maxRecDepth 20000 in
theorem c287 : Nat.Prime 1129 :=
  checked (a:=11) (fs:=[(2,3),(3,1),(47,1)]) (by decide) (more c6 (more c12 (more c82 none))) rfl

set_option maxRecDepth 20000 in
theorem c288 : Nat.Prime 32074891 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(5,1),(947,1),(1129,1)]) (by decide) (more c6 (more c12 (more c7 (more c286 (more c287 none))))) rfl

set_option maxRecDepth 20000 in
theorem c289 : Nat.Prime 43904059480974401 :=
  checked (a:=3) (fs:=[(2,6),(5,2),(855499,1),(32074891,1)]) (by decide) (more c6 (more c7 (more c285 (more c288 none)))) rfl

set_option maxRecDepth 20000 in
theorem c290 : Nat.Prime 1805598350214553215527 :=
  checked (a:=5) (fs:=[(2,1),(20563,1),(43904059480974401,1)]) (by decide) (more c6 (more c283 (more c289 none))) rfl

set_option maxRecDepth 20000 in
theorem c291 : Nat.Prime 8273 :=
  checked (a:=3) (fs:=[(2,4),(11,1),(47,1)]) (by decide) (more c6 (more c13 (more c82 none))) rfl

set_option maxRecDepth 20000 in
theorem c292 : Nat.Prime 3121 :=
  checked (a:=7) (fs:=[(2,4),(3,1),(5,1),(13,1)]) (by decide) (more c6 (more c12 (more c7 (more c26 none)))) rfl

theorem c293 : Nat.Prime 983 := by decide

set_option maxRecDepth 20000 in
theorem c294 : Nat.Prime 13763 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(983,1)]) (by decide) (more c6 (more c10 (more c293 none))) rfl

set_option maxRecDepth 20000 in
theorem c295 : Nat.Prime 4467249593 :=
  checked (a:=3) (fs:=[(2,3),(13,1),(3121,1),(13763,1)]) (by decide) (more c6 (more c26 (more c292 (more c294 none)))) rfl

set_option maxRecDepth 20000 in
theorem c296 : Nat.Prime 14080770717137 :=
  checked (a:=3) (fs:=[(2,4),(197,1),(4467249593,1)]) (by decide) (more c6 (more c66 (more c295 none))) rfl

set_option maxRecDepth 20000 in
theorem c297 : Nat.Prime 3611196700429106431001 :=
  checked (a:=3) (fs:=[(2,3),(5,3),(31,1),(8273,1),(14080770717137,1)]) (by decide) (more c6 (more c7 (more c42 (more c291 (more c296 none))))) rfl

theorem c298 : Nat.Prime 191 := by decide

theorem c299 : Nat.Prime 599 := by decide

set_option maxRecDepth 20000 in
theorem c300 : Nat.Prime 17583047 :=
  checked (a:=5) (fs:=[(2,1),(13,1),(599,1),(1129,1)]) (by decide) (more c6 (more c26 (more c299 (more c287 none)))) rfl

theorem c301 : Nat.Prime 389 := by decide

set_option maxRecDepth 20000 in
theorem c302 : Nat.Prime 590647 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(7,4),(41,1)]) (by decide) (more c6 (more c12 (more c10 (more c80 none)))) rfl

set_option maxRecDepth 20000 in
theorem c303 : Nat.Prime 2362589 :=
  checked (a:=2) (fs:=[(2,2),(590647,1)]) (by decide) (more c6 (more c302 none)) rfl

set_option maxRecDepth 20000 in
theorem c304 : Nat.Prime 27571413631 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(5,1),(389,1),(2362589,1)]) (by decide) (more c6 (more c12 (more c7 (more c301 (more c303 none))))) rfl

set_option maxRecDepth 20000 in
theorem c305 : Nat.Prime 7222393400858212861987 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(13,1),(191,1),(17583047,1),(27571413631,1)]) (by decide) (more c6 (more c12 (more c26 (more c298 (more c300 (more c304 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c306 : Nat.Prime 2707 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(11,1),(41,1)]) (by decide) (more c6 (more c12 (more c13 (more c80 none)))) rfl

set_option maxRecDepth 20000 in
theorem c307 : Nat.Prime 230246593 :=
  checked (a:=5) (fs:=[(2,6),(3,1),(443,1),(2707,1)]) (by decide) (more c6 (more c12 (more c135 (more c306 none)))) rfl

theorem c308 : Nat.Prime 547 := by decide

theorem c309 : Nat.Prime 241 := by decide

set_option maxRecDepth 20000 in
theorem c310 : Nat.Prime 10819937 :=
  checked (a:=3) (fs:=[(2,5),(23,1),(61,1),(241,1)]) (by decide) (more c6 (more c35 (more c54 (more c309 none)))) rfl

set_option maxRecDepth 20000 in
theorem c311 : Nat.Prime 295925276951 :=
  checked (a:=13) (fs:=[(2,1),(5,2),(547,1),(10819937,1)]) (by decide) (more c6 (more c7 (more c308 (more c310 none)))) rfl

set_option maxRecDepth 20000 in
theorem c312 : Nat.Prime 14444786801716425723917 :=
  checked (a:=2) (fs:=[(2,2),(53,1),(230246593,1),(295925276951,1)]) (by decide) (more c6 (more c1 (more c307 (more c311 none)))) rfl

theorem c313 : Nat.Prime 223 := by decide

theorem c314 : Nat.Prime 211 := by decide

theorem c315 : Nat.Prime 569 := by decide

set_option maxRecDepth 20000 in
theorem c316 : Nat.Prime 40177 :=
  checked (a:=10) (fs:=[(2,4),(3,4),(31,1)]) (by decide) (more c6 (more c12 (more c42 none))) rfl

set_option maxRecDepth 20000 in
theorem c317 : Nat.Prime 642833 :=
  checked (a:=3) (fs:=[(2,4),(40177,1)]) (by decide) (more c6 (more c316 none)) rfl

set_option maxRecDepth 20000 in
theorem c318 : Nat.Prime 7713997 :=
  checked (a:=6) (fs:=[(2,2),(3,1),(642833,1)]) (by decide) (more c6 (more c12 (more c317 none))) rfl

set_option maxRecDepth 20000 in
theorem c319 : Nat.Prime 11925839363 :=
  checked (a:=2) (fs:=[(2,1),(773,1),(7713997,1)]) (by decide) (more c6 (more c164 (more c318 none))) rfl

set_option maxRecDepth 20000 in
theorem c320 : Nat.Prime 85908260884945021 :=
  checked (a:=7) (fs:=[(2,2),(3,1),(5,1),(211,1),(569,1),(11925839363,1)]) (by decide) (more c6 (more c12 (more c7 (more c314 (more c315 (more c319 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c321 : Nat.Prime 4982679131326811219 :=
  checked (a:=2) (fs:=[(2,1),(29,1),(85908260884945021,1)]) (by decide) (more c6 (more c0 (more c320 none))) rfl

set_option maxRecDepth 20000 in
theorem c322 : Nat.Prime 28889573603432851447763 :=
  checked (a:=2) (fs:=[(2,1),(13,1),(223,1),(4982679131326811219,1)]) (by decide) (more c6 (more c26 (more c313 (more c321 none)))) rfl

set_option maxRecDepth 20000 in
theorem c323 : Nat.Prime 25801 :=
  checked (a:=7) (fs:=[(2,3),(3,1),(5,2),(43,1)]) (by decide) (more c6 (more c12 (more c7 (more c24 none)))) rfl

set_option maxRecDepth 20000 in
theorem c324 : Nat.Prime 5333 :=
  checked (a:=2) (fs:=[(2,2),(31,1),(43,1)]) (by decide) (more c6 (more c42 (more c24 none))) rfl

set_option maxRecDepth 20000 in
theorem c325 : Nat.Prime 106661 :=
  checked (a:=2) (fs:=[(2,2),(5,1),(5333,1)]) (by decide) (more c6 (more c7 (more c324 none))) rfl

set_option maxRecDepth 20000 in
theorem c326 : Nat.Prime 853289 :=
  checked (a:=3) (fs:=[(2,3),(106661,1)]) (by decide) (more c6 (more c325 none)) rfl

set_option maxRecDepth 20000 in
theorem c327 : Nat.Prime 42664451 :=
  checked (a:=2) (fs:=[(2,1),(5,2),(853289,1)]) (by decide) (more c6 (more c7 (more c326 none))) rfl

set_option maxRecDepth 20000 in
theorem c328 : Nat.Prime 113279 :=
  checked (a:=11) (fs:=[(2,1),(11,1),(19,1),(271,1)]) (by decide) (more c6 (more c13 (more c14 (more c106 none)))) rfl

set_option maxRecDepth 20000 in
theorem c329 : Nat.Prime 906233 :=
  checked (a:=3) (fs:=[(2,3),(113279,1)]) (by decide) (more c6 (more c328 none)) rfl

set_option maxRecDepth 20000 in
theorem c330 : Nat.Prime 328056347 :=
  checked (a:=2) (fs:=[(2,1),(181,1),(906233,1)]) (by decide) (more c6 (more c276 (more c329 none))) rfl

set_option maxRecDepth 20000 in
theorem c331 : Nat.Prime 57779147206865702895521 :=
  checked (a:=3) (fs:=[(2,5),(5,1),(25801,1),(42664451,1),(328056347,1)]) (by decide) (more c6 (more c7 (more c323 (more c327 (more c330 none))))) rfl

set_option maxRecDepth 20000 in
theorem c332 : Nat.Prime 327133 :=
  checked (a:=14) (fs:=[(2,2),(3,3),(13,1),(233,1)]) (by decide) (more c6 (more c12 (more c26 (more c63 none)))) rfl

set_option maxRecDepth 20000 in
theorem c333 : Nat.Prime 22899311 :=
  checked (a:=7) (fs:=[(2,1),(5,1),(7,1),(327133,1)]) (by decide) (more c6 (more c7 (more c10 (more c332 none)))) rfl

set_option maxRecDepth 20000 in
theorem c334 : Nat.Prime 3259 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(181,1)]) (by decide) (more c6 (more c12 (more c276 none))) rfl

set_option maxRecDepth 20000 in
theorem c335 : Nat.Prime 4049 :=
  checked (a:=3) (fs:=[(2,4),(11,1),(23,1)]) (by decide) (more c6 (more c13 (more c35 none))) rfl

theorem c336 : Nat.Prime 431 := by decide

set_option maxRecDepth 20000 in
theorem c337 : Nat.Prime 3449 :=
  checked (a:=3) (fs:=[(2,3),(431,1)]) (by decide) (more c6 (more c336 none)) rfl

set_option maxRecDepth 20000 in
theorem c338 : Nat.Prime 2731609 :=
  checked (a:=14) (fs:=[(2,3),(3,2),(11,1),(3449,1)]) (by decide) (more c6 (more c12 (more c13 (more c337 none)))) rfl

set_option maxRecDepth 20000 in
theorem c339 : Nat.Prime 72090936593639 :=
  checked (a:=13) (fs:=[(2,1),(3259,1),(4049,1),(2731609,1)]) (by decide) (more c6 (more c334 (more c335 (more c338 none)))) rfl

set_option maxRecDepth 20000 in
theorem c340 : Nat.Prime 115558294413731405791031 :=
  checked (a:=7) (fs:=[(2,1),(5,1),(7,1),(22899311,1),(72090936593639,1)]) (by decide) (more c6 (more c7 (more c10 (more c333 (more c339 none))))) rfl

set_option maxRecDepth 20000 in
theorem c341 : Nat.Prime 52529 :=
  checked (a:=3) (fs:=[(2,4),(7,2),(67,1)]) (by decide) (more c6 (more c10 (more c145 none))) rfl

set_option maxRecDepth 20000 in
theorem c342 : Nat.Prime 296843 :=
  checked (a:=2) (fs:=[(2,1),(7,2),(13,1),(233,1)]) (by decide) (more c6 (more c10 (more c26 (more c63 none)))) rfl

set_option maxRecDepth 20000 in
theorem c343 : Nat.Prime 17987796347 :=
  checked (a:=2) (fs:=[(2,1),(13,1),(23,1),(37,1),(787,1),(1033,1)]) (by decide) (more c6 (more c26 (more c35 (more c23 (more c5 (more c86 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c344 : Nat.Prime 231116588827462811581817 :=
  checked (a:=3) (fs:=[(2,3),(103,1),(52529,1),(296843,1),(17987796347,1)]) (by decide) (more c6 (more c2 (more c341 (more c342 (more c343 none))))) rfl

theorem c345 : Nat.Prime 269 := by decide

set_option maxRecDepth 20000 in
theorem c346 : Nat.Prime 2153 :=
  checked (a:=3) (fs:=[(2,3),(269,1)]) (by decide) (more c6 (more c345 none)) rfl

set_option maxRecDepth 20000 in
theorem c347 : Nat.Prime 12919 :=
  checked (a:=6) (fs:=[(2,1),(3,1),(2153,1)]) (by decide) (more c6 (more c12 (more c346 none))) rfl

theorem c348 : Nat.Prime 97 := by decide

set_option maxRecDepth 20000 in
theorem c349 : Nat.Prime 6791 :=
  checked (a:=7) (fs:=[(2,1),(5,1),(7,1),(97,1)]) (by decide) (more c6 (more c7 (more c10 (more c348 none)))) rfl

theorem c350 : Nat.Prime 73 := by decide

theorem c351 : Nat.Prime 229 := by decide

set_option maxRecDepth 20000 in
theorem c352 : Nat.Prime 601813 :=
  checked (a:=2) (fs:=[(2,2),(3,2),(73,1),(229,1)]) (by decide) (more c6 (more c12 (more c350 (more c351 none)))) rfl

set_option maxRecDepth 20000 in
theorem c353 : Nat.Prime 130581500131624621 :=
  checked (a:=10) (fs:=[(2,2),(3,1),(5,1),(13,2),(23,1),(137,1),(6791,1),(601813,1)]) (by decide) (more c6 (more c12 (more c7 (more c26 (more c35 (more c213 (more c349 (more c352 none)))))))) rfl

set_option maxRecDepth 20000 in
theorem c354 : Nat.Prime 462233177654925623163527 :=
  checked (a:=5) (fs:=[(2,1),(137,1),(12919,1),(130581500131624621,1)]) (by decide) (more c6 (more c213 (more c347 (more c353 none)))) rfl

theorem c355 : Nat.Prime 971 := by decide

theorem c356 : Nat.Prime 743 := by decide

set_option maxRecDepth 20000 in
theorem c357 : Nat.Prime 1487 :=
  checked (a:=5) (fs:=[(2,1),(743,1)]) (by decide) (more c6 (more c356 none)) rfl

set_option maxRecDepth 20000 in
theorem c358 : Nat.Prime 11897 :=
  checked (a:=3) (fs:=[(2,3),(1487,1)]) (by decide) (more c6 (more c357 none)) rfl

set_option maxRecDepth 20000 in
theorem c359 : Nat.Prime 3359 :=
  checked (a:=11) (fs:=[(2,1),(23,1),(73,1)]) (by decide) (more c6 (more c35 (more c350 none))) rfl

set_option maxRecDepth 20000 in
theorem c360 : Nat.Prime 429953 :=
  checked (a:=3) (fs:=[(2,7),(3359,1)]) (by decide) (more c6 (more c359 none)) rfl

set_option maxRecDepth 20000 in
theorem c361 : Nat.Prime 3613 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(7,1),(43,1)]) (by decide) (more c6 (more c12 (more c10 (more c24 none)))) rfl

set_option maxRecDepth 20000 in
theorem c362 : Nat.Prime 130069 :=
  checked (a:=2) (fs:=[(2,2),(3,2),(3613,1)]) (by decide) (more c6 (more c12 (more c361 none))) rfl

set_option maxRecDepth 20000 in
theorem c363 : Nat.Prime 5170242751 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(5,3),(53,1),(130069,1)]) (by decide) (more c6 (more c12 (more c7 (more c1 (more c362 none))))) rfl

set_option maxRecDepth 20000 in
theorem c364 : Nat.Prime 924466355309851246326997 :=
  checked (a:=5) (fs:=[(2,2),(3,2),(971,1),(11897,1),(429953,1),(5170242751,1)]) (by decide) (more c6 (more c12 (more c355 (more c358 (more c360 (more c363 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c365 : Nat.Prime 2371 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(5,1),(79,1)]) (by decide) (more c6 (more c12 (more c7 (more c62 none)))) rfl

set_option maxRecDepth 20000 in
theorem c366 : Nat.Prime 1223437 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(43,1),(2371,1)]) (by decide) (more c6 (more c12 (more c24 (more c365 none)))) rfl

set_option maxRecDepth 20000 in
theorem c367 : Nat.Prime 1019 :=
  checked (a:=2) (fs:=[(2,1),(509,1)]) (by decide) (more c6 (more c270 none)) rfl

set_option maxRecDepth 20000 in
theorem c368 : Nat.Prime 2039 :=
  checked (a:=7) (fs:=[(2,1),(1019,1)]) (by decide) (more c6 (more c367 none)) rfl

set_option maxRecDepth 20000 in
theorem c369 : Nat.Prime 224291 :=
  checked (a:=6) (fs:=[(2,1),(5,1),(11,1),(2039,1)]) (by decide) (more c6 (more c7 (more c13 (more c368 none)))) rfl

set_option maxRecDepth 20000 in
theorem c370 : Nat.Prime 192441679 :=
  checked (a:=15) (fs:=[(2,1),(3,1),(11,1),(13,1),(224291,1)]) (by decide) (more c6 (more c12 (more c13 (more c26 (more c369 none))))) rfl

set_option maxRecDepth 20000 in
theorem c371 : Nat.Prime 8082550519 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(7,1),(192441679,1)]) (by decide) (more c6 (more c12 (more c10 (more c370 none)))) rfl

set_option maxRecDepth 20000 in
theorem c372 : Nat.Prime 270311799798202118809 :=
  checked (a:=14) (fs:=[(2,3),(3,1),(17,1),(67,1),(1223437,1),(8082550519,1)]) (by decide) (more c6 (more c12 (more c57 (more c145 (more c366 (more c371 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c373 : Nat.Prime 4865612396367638138563 :=
  checked (a:=2) (fs:=[(2,1),(3,2),(270311799798202118809,1)]) (by decide) (more c6 (more c12 (more c372 none))) rfl

set_option maxRecDepth 20000 in
theorem c374 : Nat.Prime 924466355309851246326971 :=
  checked (a:=10) (fs:=[(2,1),(5,1),(19,1),(4865612396367638138563,1)]) (by decide) (more c6 (more c7 (more c14 (more c373 none)))) rfl

set_option maxRecDepth 20000 in
theorem c375 : Nat.Prime 1848932710619702492653943 :=
  checked (a:=5) (fs:=[(2,1),(924466355309851246326971,1)]) (by decide) (more c6 (more c374 none)) rfl

set_option maxRecDepth 20000 in
theorem c376 : Nat.Prime 1303 :=
  checked (a:=6) (fs:=[(2,1),(3,1),(7,1),(31,1)]) (by decide) (more c6 (more c12 (more c10 (more c42 none)))) rfl

set_option maxRecDepth 20000 in
theorem c377 : Nat.Prime 154111 :=
  checked (a:=11) (fs:=[(2,1),(3,1),(5,1),(11,1),(467,1)]) (by decide) (more c6 (more c12 (more c7 (more c13 (more c67 none))))) rfl

set_option maxRecDepth 20000 in
theorem c378 : Nat.Prime 803226533 :=
  checked (a:=2) (fs:=[(2,2),(1303,1),(154111,1)]) (by decide) (more c6 (more c376 (more c377 none))) rfl

theorem c379 : Nat.Prime 359 := by decide

set_option maxRecDepth 20000 in
theorem c380 : Nat.Prime 356129 :=
  checked (a:=3) (fs:=[(2,5),(31,1),(359,1)]) (by decide) (more c6 (more c42 (more c379 none))) rfl

set_option maxRecDepth 20000 in
theorem c381 : Nat.Prime 1824804997 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(7,1),(61,1),(356129,1)]) (by decide) (more c6 (more c12 (more c10 (more c54 (more c380 none))))) rfl

set_option maxRecDepth 20000 in
theorem c382 : Nat.Prime 799264588687 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(73,1),(1824804997,1)]) (by decide) (more c6 (more c12 (more c350 (more c381 none)))) rfl

set_option maxRecDepth 20000 in
theorem c383 : Nat.Prime 1283981049041460064343 :=
  checked (a:=5) (fs:=[(2,1),(803226533,1),(799264588687,1)]) (by decide) (more c6 (more c378 (more c382 none))) rfl

set_option maxRecDepth 20000 in
theorem c384 : Nat.Prime 3697865421239404985307841 :=
  checked (a:=7) (fs:=[(2,6),(3,2),(5,1),(1283981049041460064343,1)]) (by decide) (more c6 (more c12 (more c7 (more c383 none)))) rfl

theorem c385 : Nat.Prime 281 := by decide

set_option maxRecDepth 20000 in
theorem c386 : Nat.Prime 6619 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(1103,1)]) (by decide) (more c6 (more c12 (more c121 none))) rfl

set_option maxRecDepth 20000 in
theorem c387 : Nat.Prime 15883879061 :=
  checked (a:=2) (fs:=[(2,2),(5,1),(7,1),(61,1),(281,1),(6619,1)]) (by decide) (more c6 (more c7 (more c10 (more c54 (more c385 (more c386 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c388 : Nat.Prime 13883 :=
  checked (a:=2) (fs:=[(2,1),(11,1),(631,1)]) (by decide) (more c6 (more c13 (more c185 none))) rfl

set_option maxRecDepth 20000 in
theorem c389 : Nat.Prime 27767 :=
  checked (a:=5) (fs:=[(2,1),(13883,1)]) (by decide) (more c6 (more c388 none)) rfl

set_option maxRecDepth 20000 in
theorem c390 : Nat.Prime 14383307 :=
  checked (a:=7) (fs:=[(2,1),(7,1),(37,1),(27767,1)]) (by decide) (more c6 (more c10 (more c23 (more c389 none)))) rfl

set_option maxRecDepth 20000 in
theorem c391 : Nat.Prime 2476661632331 :=
  checked (a:=2) (fs:=[(2,1),(5,1),(67,1),(257,1),(14383307,1)]) (by decide) (more c6 (more c7 (more c145 (more c27 (more c390 none))))) rfl

set_option maxRecDepth 20000 in
theorem c392 : Nat.Prime 4953323264663 :=
  checked (a:=5) (fs:=[(2,1),(2476661632331,1)]) (by decide) (more c6 (more c391 none)) rfl

set_option maxRecDepth 20000 in
theorem c393 : Nat.Prime 7395730842478809970615643 :=
  checked (a:=2) (fs:=[(2,1),(47,1),(15883879061,1),(4953323264663,1)]) (by decide) (more c6 (more c82 (more c387 (more c392 none)))) rfl

set_option maxRecDepth 20000 in
theorem c394 : Nat.Prime 1901 :=
  checked (a:=2) (fs:=[(2,2),(5,2),(19,1)]) (by decide) (more c6 (more c7 (more c14 none))) rfl

set_option maxRecDepth 20000 in
theorem c395 : Nat.Prime 3803 :=
  checked (a:=2) (fs:=[(2,1),(1901,1)]) (by decide) (more c6 (more c394 none)) rfl

set_option maxRecDepth 20000 in
theorem c396 : Nat.Prime 363726527 :=
  checked (a:=5) (fs:=[(2,1),(17,1),(29,1),(97,1),(3803,1)]) (by decide) (more c6 (more c57 (more c0 (more c348 (more c395 none))))) rfl

theorem c397 : Nat.Prime 193 := by decide

set_option maxRecDepth 20000 in
theorem c398 : Nat.Prime 1097 :=
  checked (a:=3) (fs:=[(2,3),(137,1)]) (by decide) (more c6 (more c213 none)) rfl

set_option maxRecDepth 20000 in
theorem c399 : Nat.Prime 1283 :=
  checked (a:=2) (fs:=[(2,1),(641,1)]) (by decide) (more c6 (more c136 none)) rfl

set_option maxRecDepth 20000 in
theorem c400 : Nat.Prime 8444707 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(1097,1),(1283,1)]) (by decide) (more c6 (more c12 (more c398 (more c399 none)))) rfl

set_option maxRecDepth 20000 in
theorem c401 : Nat.Prime 19557941413 :=
  checked (a:=5) (fs:=[(2,2),(3,1),(193,1),(8444707,1)]) (by decide) (more c6 (more c12 (more c397 (more c400 none)))) rfl

set_option maxRecDepth 20000 in
theorem c402 : Nat.Prime 56909936843359701209 :=
  checked (a:=3) (fs:=[(2,3),(363726527,1),(19557941413,1)]) (by decide) (more c6 (more c396 (more c401 none))) rfl

set_option maxRecDepth 20000 in
theorem c403 : Nat.Prime 14791461684957619941231191 :=
  checked (a:=7) (fs:=[(2,1),(5,1),(7,1),(47,1),(79,1),(56909936843359701209,1)]) (by decide) (more c6 (more c7 (more c10 (more c82 (more c62 (more c402 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c404 : Nat.Prime 1667 :=
  checked (a:=2) (fs:=[(2,1),(7,2),(17,1)]) (by decide) (more c6 (more c10 (more c57 none))) rfl

set_option maxRecDepth 20000 in
theorem c405 : Nat.Prime 23339 :=
  checked (a:=2) (fs:=[(2,1),(7,1),(1667,1)]) (by decide) (more c6 (more c10 (more c404 none))) rfl

set_option maxRecDepth 20000 in
theorem c406 : Nat.Prime 46679 :=
  checked (a:=17) (fs:=[(2,1),(23339,1)]) (by decide) (more c6 (more c405 none)) rfl

set_option maxRecDepth 20000 in
theorem c407 : Nat.Prime 560149 :=
  checked (a:=2) (fs:=[(2,2),(3,1),(46679,1)]) (by decide) (more c6 (more c12 (more c406 none))) rfl

set_option maxRecDepth 20000 in
theorem c408 : Nat.Prime 1008041 :=
  checked (a:=3) (fs:=[(2,3),(5,1),(11,1),(29,1),(79,1)]) (by decide) (more c6 (more c7 (more c13 (more c0 (more c62 none))))) rfl

set_option maxRecDepth 20000 in
theorem c409 : Nat.Prime 92862113 :=
  checked (a:=3) (fs:=[(2,5),(7,1),(31,1),(43,1),(311,1)]) (by decide) (more c6 (more c10 (more c42 (more c24 (more c118 none))))) rfl

set_option maxRecDepth 20000 in
theorem c410 : Nat.Prime 29582923369915239882462329 :=
  checked (a:=3) (fs:=[(2,3),(109,1),(647,1),(560149,1),(1008041,1),(92862113,1)]) (by decide) (more c6 (more c173 (more c235 (more c407 (more c408 (more c409 none)))))) rfl

theorem c411 : Nat.Prime 839 := by decide

set_option maxRecDepth 20000 in
theorem c412 : Nat.Prime 11503 :=
  checked (a:=3) (fs:=[(2,1),(3,4),(71,1)]) (by decide) (more c6 (more c12 (more c275 none))) rfl

set_option maxRecDepth 20000 in
theorem c413 : Nat.Prime 311683 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(7,1),(41,1),(181,1)]) (by decide) (more c6 (more c12 (more c10 (more c80 (more c276 none))))) rfl

set_option maxRecDepth 20000 in
theorem c414 : Nat.Prime 1246733 :=
  checked (a:=2) (fs:=[(2,2),(311683,1)]) (by decide) (more c6 (more c413 none)) rfl

theorem c415 : Nat.Prime 683 := by decide

set_option maxRecDepth 20000 in
theorem c416 : Nat.Prime 1367 :=
  checked (a:=5) (fs:=[(2,1),(683,1)]) (by decide) (more c6 (more c415 none)) rfl

set_option maxRecDepth 20000 in
theorem c417 : Nat.Prime 418303 :=
  checked (a:=5) (fs:=[(2,1),(3,2),(17,1),(1367,1)]) (by decide) (more c6 (more c12 (more c57 (more c416 none)))) rfl

set_option maxRecDepth 20000 in
theorem c418 : Nat.Prime 6272035183 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(7,2),(17,1),(418303,1)]) (by decide) (more c6 (more c12 (more c10 (more c57 (more c417 none))))) rfl

set_option maxRecDepth 20000 in
theorem c419 : Nat.Prime 59165846739830479764924593 :=
  checked (a:=5) (fs:=[(2,4),(7,2),(839,1),(11503,1),(1246733,1),(6272035183,1)]) (by decide) (more c6 (more c10 (more c411 (more c412 (more c414 (more c418 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c420 : Nat.Prime 1607 :=
  checked (a:=5) (fs:=[(2,1),(11,1),(73,1)]) (by decide) (more c6 (more c13 (more c350 none))) rfl

set_option maxRecDepth 20000 in
theorem c421 : Nat.Prime 18560851 :=
  checked (a:=10) (fs:=[(2,1),(3,1),(5,2),(7,1),(11,1),(1607,1)]) (by decide) (more c6 (more c12 (more c7 (more c10 (more c13 (more c420 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c422 : Nat.Prime 6961 :=
  checked (a:=13) (fs:=[(2,4),(3,1),(5,1),(29,1)]) (by decide) (more c6 (more c12 (more c7 (more c0 none)))) rfl

set_option maxRecDepth 20000 in
theorem c423 : Nat.Prime 11971 :=
  checked (a:=10) (fs:=[(2,1),(3,2),(5,1),(7,1),(19,1)]) (by decide) (more c6 (more c12 (more c7 (more c10 (more c14 none))))) rfl

set_option maxRecDepth 20000 in
theorem c424 : Nat.Prime 188492756323 :=
  checked (a:=2) (fs:=[(2,1),(3,1),(13,1),(29,1),(6961,1),(11971,1)]) (by decide) (more c6 (more c12 (more c26 (more c0 (more c422 (more c423 none)))))) rfl

set_option maxRecDepth 20000 in
theorem c425 : Nat.Prime 30158841011681 :=
  checked (a:=3) (fs:=[(2,5),(5,1),(188492756323,1)]) (by decide) (more c6 (more c7 (more c424 none))) rfl

set_option maxRecDepth 20000 in
theorem c426 : Nat.Prime 118331693479660959529849153 :=
  checked (a:=5) (fs:=[(2,6),(3,2),(367,1),(18560851,1),(30158841011681,1)]) (by decide) (more c6 (more c12 (more c110 (more c421 (more c425 none))))) rfl

theorem c427 : Nat.Prime 283 := by decide

set_option maxRecDepth 20000 in
theorem c428 : Nat.Prime 2003 :=
  checked (a:=5) (fs:=[(2,1),(7,1),(11,1),(13,1)]) (by decide) (more c6 (more c10 (more c13 (more c26 none)))) rfl

set_option maxRecDepth 20000 in
theorem c429 : Nat.Prime 4007 :=
  checked (a:=5) (fs:=[(2,1),(2003,1)]) (by decide) (more c6 (more c428 none)) rfl

set_option maxRecDepth 20000 in
theorem c430 : Nat.Prime 104183 :=
  checked (a:=5) (fs:=[(2,1),(13,1),(4007,1)]) (by decide) (more c6 (more c26 (more c429 none))) rfl

set_option maxRecDepth 20000 in
theorem c431 : Nat.Prime 208367 :=
  checked (a:=5) (fs:=[(2,1),(104183,1)]) (by decide) (more c6 (more c430 none)) rfl

set_option maxRecDepth 20000 in
theorem c432 : Nat.Prime 4561 :=
  checked (a:=11) (fs:=[(2,4),(3,1),(5,1),(19,1)]) (by decide) (more c6 (more c12 (more c7 (more c14 none)))) rfl

set_option maxRecDepth 20000 in
theorem c433 : Nat.Prime 5847203 :=
  checked (a:=2) (fs:=[(2,1),(641,1),(4561,1)]) (by decide) (more c6 (more c136 (more c432 none))) rfl

set_option maxRecDepth 20000 in
theorem c434 : Nat.Prime 6230797 :=
  checked (a:=6) (fs:=[(2,2),(3,1),(11,1),(13,1),(3631,1)]) (by decide) (more c6 (more c12 (more c13 (more c26 (more c175 none))))) rfl

set_option maxRecDepth 20000 in
theorem c435 : Nat.Prime 3286991485546137764718031 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(5,1),(17,1),(283,1),(208367,1),(5847203,1),(6230797,1)]) (by decide) (more c6 (more c12 (more c7 (more c57 (more c427 (more c431 (more c433 (more c434 none)))))))) rfl

set_option maxRecDepth 20000 in
theorem c436 : Nat.Prime 236663386959321919059698233 :=
  checked (a:=10) (fs:=[(2,3),(3,2),(3286991485546137764718031,1)]) (by decide) (more c6 (more c12 (more c435 none))) rfl

theorem c437 : Nat.Prime 331 := by decide

set_option maxRecDepth 20000 in
theorem c438 : Nat.Prime 15889 :=
  checked (a:=21) (fs:=[(2,4),(3,1),(331,1)]) (by decide) (more c6 (more c12 (more c437 none))) rfl

set_option maxRecDepth 20000 in
theorem c439 : Nat.Prime 124379093 :=
  checked (a:=2) (fs:=[(2,2),(19,1),(103,1),(15889,1)]) (by decide) (more c6 (more c14 (more c2 (more c438 none)))) rfl

set_option maxRecDepth 20000 in
theorem c440 : Nat.Prime 4133 :=
  checked (a:=2) (fs:=[(2,2),(1033,1)]) (by decide) (more c6 (more c86 none)) rfl

set_option maxRecDepth 20000 in
theorem c441 : Nat.Prime 752207 :=
  checked (a:=7) (fs:=[(2,1),(7,1),(13,1),(4133,1)]) (by decide) (more c6 (more c10 (more c26 (more c440 none)))) rfl

set_option maxRecDepth 20000 in
theorem c442 : Nat.Prime 13539727 :=
  checked (a:=3) (fs:=[(2,1),(3,2),(752207,1)]) (by decide) (more c6 (more c12 (more c441 none))) rfl

set_option maxRecDepth 20000 in
theorem c443 : Nat.Prime 48795671 :=
  checked (a:=19) (fs:=[(2,1),(5,1),(7,2),(11,2),(823,1)]) (by decide) (more c6 (more c7 (more c10 (more c13 (more c193 none))))) rfl

set_option maxRecDepth 20000 in
theorem c444 : Nat.Prime 19820401923654511 :=
  checked (a:=7) (fs:=[(2,1),(3,1),(5,1),(13539727,1),(48795671,1)]) (by decide) (more c6 (more c12 (more c7 (more c442 (more c443 none))))) rfl

set_option maxRecDepth 20000 in
theorem c445 : Nat.Prime 473326773918643838119396417 :=
  checked (a:=5) (fs:=[(2,6),(3,1),(124379093,1),(19820401923654511,1)]) (by decide) (more c6 (more c12 (more c439 (more c444 none)))) rfl

theorem c446 : Nat.Prime 563 := by decide

set_option maxRecDepth 20000 in
theorem c447 : Nat.Prime 1873 :=
  checked (a:=10) (fs:=[(2,4),(3,2),(13,1)]) (by decide) (more c6 (more c12 (more c26 none))) rfl

set_option maxRecDepth 20000 in
theorem c448 : Nat.Prime 38861 :=
  checked (a:=14) (fs:=[(2,2),(5,1),(29,1),(67,1)]) (by decide) (more c6 (more c7 (more c0 (more c145 none)))) rfl

set_option maxRecDepth 20000 in
theorem c449 : Nat.Prime 2267 :=
  checked (a:=2) (fs:=[(2,1),(11,1),(103,1)]) (by decide) (more c6 (more c13 (more c2 none))) rfl

set_option maxRecDepth 20000 in
theorem c450 : Nat.Prime 58943 :=
  checked (a:=5) (fs:=[(2,1),(13,1),(2267,1)]) (by decide) (more c6 (more c26 (more c449 none))) rfl

theorem c451 : Nat.Prime 521 := by decide

set_option maxRecDepth 20000 in
theorem c452 : Nat.Prime 5229799 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(7,1),(239,1),(521,1)]) (by decide) (more c6 (more c12 (more c10 (more c90 (more c451 none))))) rfl

set_option maxRecDepth 20000 in
theorem c453 : Nat.Prime 770033586057587 :=
  checked (a:=2) (fs:=[(2,1),(1249,1),(58943,1),(5229799,1)]) (by decide) (more c6 (more c31 (more c450 (more c452 none)))) rfl

set_option maxRecDepth 20000 in
theorem c454 : Nat.Prime 946653547837287676238792791 :=
  checked (a:=3) (fs:=[(2,1),(3,1),(5,1),(563,1),(1873,1),(38861,1),(770033586057587,1)]) (by decide) (more c6 (more c12 (more c7 (more c446 (more c447 (more c448 (more c453 none))))))) rfl

end PrimePathCheck
/-! The order argument for the positive direction of Proth's criterion adapts
the catalogue proof of ProthPrime.proth_primality_criterion, by AkairoMono and
earlier contributors (open-math-agents commit 860f3031018edd304355e6f6c30d7ae66a34dc8b).
The certificate checker and prime-path bounds are specific to these rows. -/
namespace PrimePathCheck

def prothValue (v : ℕ × ℕ × ℕ) : ℕ := v.1 * 2^(v.2.1+1) + 1

def prothOK (v : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < v.1 ∧ v.1 < 2^(v.2.1+1)) &&
  (modPower v.2.2 (v.1 * 2^v.2.1) (prothValue v) == prothValue v - 1)

theorem checkedProth (v : ℕ × ℕ × ℕ) (ok : prothOK v = true) : (prothValue v).Prime := by
  obtain ⟨k,m,g⟩ := v
  obtain ⟨hsize,hcheck⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hk,hkn⟩ := of_decide_eq_true hsize
  let N := k*2^(m+1)+1
  change 0 < k at hk
  change k < 2^(m+1) at hkn
  change Nat.Prime N
  have hpow : modPower g (k*2^m) N = N-1 := by simpa only [beq_iff_eq, prothValue, N] using hcheck
  have hN1 : k*2^(m+1) = 2*(k*2^m) := by ring
  have ht1 : 0 < k*2^m := Nat.mul_pos hk (by positivity)
  have hN : k*2^(m+1)+1 = N := rfl
  have ha : (g : ZMod N)^(k*2^m) = -1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← modPower_spec, hpow,
      Nat.cast_pred (by omega), ZMod.natCast_self, zero_sub]
  by_contra hnp
  have hq := Nat.minFac_prime (by omega : N ≠ 1)
  have hqd := Nat.minFac_dvd N
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have := Fact.mk hq
  have : Fact (2 < N.minFac) := ⟨lt_of_le_of_ne hq.two_le fun h => by
    obtain ⟨c,hc⟩ := hqd; rw [← h] at hc; omega⟩
  let c := ZMod.castHom hqd (ZMod N.minFac) (g : ZMod N) ^ k
  have hc1 : c ^ 2 ^ m = -1 := by
    rw [show c = ZMod.castHom hqd (ZMod N.minFac) (g : ZMod N) ^ k from rfl,
      ← pow_mul, ← map_pow, ha, map_neg, map_one]
  have hord : orderOf c = 2^(m+1) :=
    orderOf_eq_prime_pow (by rw [hc1]; exact ZMod.neg_one_ne_one)
      (by rw [pow_succ, pow_mul, hc1]; norm_num)
  have hc0 : c ≠ 0 := fun h => by simp [h, zero_pow (by positivity : 2^m ≠ 0)] at hc1
  have hle : 2^(m+1)+1 ≤ N.minFac := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega)
      (hord ▸ ZMod.orderOf_dvd_card_sub_one hc0)
    omega
  nlinarith

end PrimePathCheck

namespace DoubleLower
open OMA.S_oeis_a229607 OMA.R_oeis_a229607_R1 PrimePathCheck

private theorem step_mono : Monotone step := by
  intro p q hpq
  exact Nat.findGreatest_mono_right Nat.Prime (by omega : 2*p-1 ≤ 2*q-1)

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


private theorem second : newStart [2] = 11 := by
  apply newStart_eq (by decide : Nat.Prime 11)
  · intro s hs
    have he : s = 2 := by simpa using hs
    subst s
    exact avoid 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,2,by decide +kernel⟩
    · exact ⟨2,by simp,3,by decide +kernel⟩

private theorem third : newStart [2, 11] = 17 := by
  apply newStart_eq (by decide : Nat.Prime 17)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact avoid 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,2,by decide +kernel⟩
    · exact ⟨2,by simp,3,by decide +kernel⟩
    · exact ⟨11,by simp,0,rfl⟩
    · exact ⟨2,by simp,4,by decide +kernel⟩

private theorem fourth : newStart [2, 11, 17] = 29 := by
  apply newStart_eq (by decide : Nat.Prime 29)
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact avoid 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    · exact avoid 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro p hp hl
    have choices : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by interval_cases p <;> norm_num at *
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2,by simp,0,rfl⟩
    · exact ⟨2,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,2,by decide +kernel⟩
    · exact ⟨2,by simp,3,by decide +kernel⟩
    · exact ⟨11,by simp,0,rfl⟩
    · exact ⟨2,by simp,4,by decide +kernel⟩
    · exact ⟨17,by simp,0,rfl⟩
    · exact ⟨11,by simp,1,by decide +kernel⟩
    · exact ⟨2,by simp,5,by decide +kernel⟩

private theorem starts_succ (r : ℕ) : starts (r+1) = starts r ++ [newStart (starts r)] := rfl

private theorem starts_one : starts 1 = [2] := by
  rw [starts_succ 0, show starts 0 = [] from rfl, first] <;> rfl
private theorem starts_two : starts 2 = [2,11] := by
  rw [starts_succ 1, starts_one, second] <;> rfl
private theorem starts_three : starts 3 = [2,11,17] := by
  rw [starts_succ 2, starts_two, third] <;> rfl
private theorem starts_four : starts 4 = [2,11,17,29] := by
  rw [starts_succ 3, starts_three, fourth] <;> rfl

private theorem start0 : start 0 = 2 := by unfold start; rw [starts_one] <;> rfl
private theorem start1 : start 1 = 11 := by unfold start; rw [starts_two] <;> rfl
private theorem start2 : start 2 = 17 := by unfold start; rw [starts_three] <;> rfl
private theorem start3 : start 3 = 29 := by unfold start; rw [starts_four] <;> rfl



private theorem one_step {p q r k : ℕ} (prev : p ≤ T r k) (hp : q.Prime) (h : q < 2*p) :
    q ≤ T r (k+1) := by
  change q ≤ step^[k+1] (start r)
  rw [Function.iterate_succ_apply']
  apply Nat.le_findGreatest (P := Nat.Prime) _ hp
  change q ≤ 2*T r k - 1
  omega

private def prothChain : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | p, v::vs => prothOK v && decide (prothValue v < 2*p) && prothChain (prothValue v) vs

private def terminal : ℕ → List (ℕ × ℕ × ℕ) → ℕ
  | p, [] => p
  | _, v::vs => terminal (prothValue v) vs

private theorem orbit {p a : ℕ} (hp : p ≤ a) (xs : List (ℕ × ℕ × ℕ))
    (ok : prothChain p xs = true) : terminal p xs ≤ step^[xs.length] a := by
  induction xs generalizing p a with
  | nil => exact hp
  | cons v vs ih =>
    obtain ⟨hh,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hc,hd⟩ := Bool.and_eq_true_iff.mp hh
    have hq := checkedProth v hc
    have hg : prothValue v < 2*p := of_decide_eq_true hd
    have hle : prothValue v ≤ step a := Nat.le_findGreatest (by omega : prothValue v ≤ 2*a-1) hq
    exact ih hle tail

private theorem extend {p r k : ℕ} (hp : p ≤ T r k) (xs : List (ℕ × ℕ × ℕ))
    (ok : prothChain p xs = true) : terminal p xs ≤ T r (k+xs.length) := by
  have h := orbit hp xs ok
  change terminal p xs ≤ step^[k+xs.length] (start r)
  rw [Nat.add_comm k xs.length, Function.iterate_add_apply]
  exact h

private def path3_85 : List (ℕ × ℕ × ℕ) := [
  (26905512067887,45,11),
  (53811024135693,45,5),
  (53811024135645,46,11),
  (107622048271271,46,3),
  (107622048271225,47,3),
  (215244096542365,47,3),
  (215244096542183,48,3),
  (430488193084265,48,3),
  (430488193084099,49,3),
  (860976386168137,49,3),
  (860976386167941,50,11),
  (1721952772335881,50,3),
  (1721952772335807,51,5),
  (3443905544671573,51,3),
  (3443905544671271,52,3)]
set_option maxRecDepth 10000 in
private theorem ok3_85 : prothChain 946653547837287676238792791 path3_85 = true := by decide +kernel

private def path3_100 : List (ℕ × ℕ × ℕ) := [
  (6887811089342535,52,13),
  (6887811089342437,53,3),
  (13775622178684833,53,5),
  (13775622178684799,54,3),
  (27551244357369497,54,3),
  (27551244357369471,55,5),
  (55102488714738915,55,13),
  (55102488714738915,56,7),
  (110204977429477823,56,3),
  (110204977429477723,57,3),
  (220409954858955309,57,5),
  (220409954858955309,58,5),
  (440819909717910599,58,3),
  (440819909717910493,59,3),
  (881639819435820903,59,11)]
set_option maxRecDepth 10000 in
private theorem ok3_100 : prothChain 31019943455361442283788888440833 path3_100 = true := by decide +kernel

private def path3_115 : List (ℕ × ℕ × ℕ) := [
  (881639819435820873,60,5),
  (1763279638871641701,60,5),
  (1763279638871641689,61,5),
  (3526559277743283279,61,5),
  (3526559277743283275,62,3),
  (7053118555486566549,62,5),
  (7053118555486566523,63,3),
  (14106237110973132957,63,5),
  (14106237110973132875,64,3),
  (28212474221946265665,64,7),
  (28212474221946265549,65,3),
  (56424948443892531039,65,5),
  (56424948443892530937,66,5),
  (112849896887785061717,66,3),
  (112849896887785061685,67,13)]
set_option maxRecDepth 10000 in
private theorem ok3_115 : prothChain 1016461507145255525307212053063139329 path3_115 = true := by decide +kernel

private def path3_130 : List (ℕ × ℕ × ℕ) := [
  (225699793775570123337,67,5),
  (225699793775570123321,68,3),
  (451399587551140246505,68,3),
  (451399587551140246363,69,3),
  (902799175102280492703,69,5),
  (902799175102280492351,70,3),
  (1805598350204560984695,70,13),
  (1805598350204560984627,71,3),
  (3611196700409121969201,71,5),
  (3611196700409121969185,72,3),
  (7222393400818243938281,72,3),
  (7222393400818243938235,73,3),
  (14444786801636487876457,73,3),
  (14444786801636487876221,74,3),
  (28889573603272975752429,74,5)]
set_option maxRecDepth 10000 in
private theorem ok3_130 : prothChain 33307410666135728951005990466948022927361 path3_130 = true := by decide +kernel

private def path3_145 : List (ℕ × ℕ × ℕ) := [
  (28889573603272975752207,75,5),
  (57779147206545951504211,75,3),
  (57779147206545951504005,76,3),
  (115558294413091903007963,76,3),
  (115558294413091903007943,77,5),
  (231116588826183806015833,77,3),
  (231116588826183806015799,78,5),
  (462233177652367612031387,78,3),
  (462233177652367612031367,79,5),
  (924466355304735224062713,79,11),
  (924466355304735224062553,80,3),
  (1848932710609470448125093,80,5),
  (1848932710609470448124857,81,3),
  (3697865421218940896249599,81,3),
  (3697865421218940896249229,82,5)]
set_option maxRecDepth 10000 in
private theorem ok3_145 : prothChain 1091417232707935564795792699264167552768540673 path3_145 = true := by decide +kernel

private def path3_160 : List (ℕ × ℕ × ℕ) := [
  (7395730842437881792498391,82,3),
  (7395730842437881792498303,83,3),
  (14791461684875763584996601,83,5),
  (14791461684875763584996499,84,11),
  (29582923369751527169992835,84,3),
  (29582923369751527169992749,85,5),
  (59165846739503054339985487,85,3),
  (59165846739503054339985455,86,3),
  (118331693479006108679970467,86,3),
  (118331693479006108679970417,87,5),
  (236663386958012217359940667,87,3),
  (236663386958012217359940605,88,3),
  (473326773916024434719880963,88,5),
  (473326773916024434719880793,89,3),
  (946653547832048869439761557,89,11)]
set_option maxRecDepth 10000 in
private theorem ok3_160 : prothChain 35763559881373632586631973798837928998052332306433 path3_160 = true := by decide +kernel

private def path3_175 : List (ℕ × ℕ × ℕ) := [
  (946653547832048869439761545,90,13),
  (1893307095664097738879523089,90,3),
  (1893307095664097738879523063,91,7),
  (3786614191328195477759045961,91,5),
  (3786614191328195477759045595,92,7),
  (7573228382656390955518091145,92,11),
  (7573228382656390955518091145,93,7),
  (15146456765312781911036181945,93,31),
  (15146456765312781911036181909,94,5),
  (30292913530625563822072363551,94,7),
  (30292913530625563822072363453,95,3),
  (60585827061251127644144726877,95,5),
  (60585827061251127644144726345,96,3),
  (121171654122502255288289452551,96,5),
  (121171654122502255288289452543,97,3)]
set_option maxRecDepth 10000 in
private theorem ok3_175 : prothChain 1171900330192851192598705678956727924696429542682656769 path3_175 = true := by decide +kernel

private def path3_190 : List (ℕ × ℕ × ℕ) := [
  (242343308245004510576578904997,97,17),
  (242343308245004510576578904967,98,5),
  (484686616490009021153157809861,98,3),
  (484686616490009021153157809557,99,3),
  (969373232980018042306315619043,99,7),
  (969373232980018042306315618883,100,3),
  (1938746465960036084612631237603,100,5),
  (1938746465960036084612631237037,101,3),
  (3877492931920072169225262473907,101,11),
  (3877492931920072169225262473781,102,11),
  (7754985863840144338450524947555,102,3),
  (7754985863840144338450524947391,103,5),
  (15509971727680288676901049894767,103,5),
  (15509971727680288676901049894763,104,3),
  (31019943455360577353802099789525,104,7)]
set_option maxRecDepth 10000 in
private theorem ok3_190 : prothChain 38400830019759347879074379209689933659997308694300083617793 path3_190 = true := by decide +kernel

private def path3_205 : List (ℕ × ℕ × ℕ) := [
  (31019943455360577353802099789349,105,3),
  (62039886910721154707604199578405,105,7),
  (62039886910721154707604199578155,106,3),
  (124079773821442309415208399156135,106,7),
  (124079773821442309415208399156075,107,7),
  (248159547642884618830416798311505,107,17),
  (248159547642884618830416798311489,108,3),
  (496319095285769237660833596622823,108,3),
  (496319095285769237660833596622767,109,11),
  (992638190571538475321667193245279,109,5),
  (992638190571538475321667193244981,110,3),
  (1985276381143076950643334386489867,110,3),
  (1985276381143076950643334386489725,111,3),
  (3970552762286153901286668772979115,111,11),
  (3970552762286153901286668772979111,112,3)]
set_option maxRecDepth 10000 in
private theorem ok3_205 : prothChain 1258318398087474311301509255449072966848160505943727438351564801 path3_205 = true := by decide +kernel

private def path3_220 : List (ℕ × ℕ × ℕ) := [
  (7941105524572307802573337545957905,112,3),
  (7941105524572307802573337545957685,113,3),
  (15882211049144615605146675091915369,113,3),
  (15882211049144615605146675091915335,114,7),
  (31764422098289231210293350183830189,114,3),
  (31764422098289231210293350183830083,115,3),
  (63528844196578462420586700367660035,115,7),
  (63528844196578462420586700367659351,116,5),
  (127057688393156924841173400735318291,116,5),
  (127057688393156924841173400735318159,117,5),
  (254115376786313849682346801470636123,117,5),
  (254115376786313849682346801470636119,118,3),
  (508230753572627699364693602941272107,118,3),
  (508230753572627699364693602941272073,119,3),
  (1016461507145255398729387205882544141,119,5)]
set_option maxRecDepth 10000 in
private theorem ok3_220 : prothChain 41232577268530358232727855281723531251474131838881302858882258829313 path3_220 = true := by decide +kernel

private def path3_235 : List (ℕ × ℕ × ℕ) := [
  (1016461507145255398729387205882544113,120,3),
  (2032923014290510797458774411765088063,120,5),
  (2032923014290510797458774411765088043,121,3),
  (4065846028581021594917548823530175455,121,3),
  (4065846028581021594917548823530175397,122,5),
  (8131692057162043189835097647060350061,122,3),
  (8131692057162043189835097647060350057,123,3),
  (16263384114324086379670195294120700017,123,3),
  (16263384114324086379670195294120699959,124,17),
  (32526768228648172759340390588241399579,124,19),
  (32526768228648172759340390588241399549,125,5),
  (65053536457296345518680781176482798987,125,11),
  (65053536457296345518680781176482798717,126,5),
  (130107072914592691037361562352965597217,126,3),
  (130107072914592691037361562352965596975,127,7)]
set_option maxRecDepth 10000 in
private theorem ok3_235 : prothChain 1351109091935202778570026361871372749887060740330323872370402003009929217 path3_235 = true := by decide +kernel

private def path3_250 : List (ℕ × ℕ × ℕ) := [
  (260214145829185382074723124705931193941,127,5),
  (260214145829185382074723124705931193901,128,3),
  (520428291658370764149446249411862387731,128,3),
  (520428291658370764149446249411862387613,129,3),
  (1040856583316741528298892498823724775083,129,5),
  (1040856583316741528298892498823724774551,130,3),
  (2081713166633483056597784997647449548987,130,5),
  (2081713166633483056597784997647449548775,131,3),
  (4163426333266966113195569995294899097015,131,3),
  (4163426333266966113195569995294899096765,132,11),
  (8326852666533932226391139990589798193515,132,7),
  (8326852666533932226391139990589798193365,133,7),
  (16653705333067864452782279981179596386433,133,5),
  (16653705333067864452782279981179596386325,134,37),
  (33307410666135728905564559962359192772631,134,3)]
set_option maxRecDepth 10000 in
private theorem ok3_250 : prothChain 44273142724532724648182623825801124208493146744176981258152792608395073945601 path3_250 = true := by decide +kernel

private def path3_265 : List (ℕ × ℕ × ℕ) := [
  (33307410666135728905564559962359192772531,135,3),
  (66614821332271457811129119924718385544545,135,3),
  (66614821332271457811129119924718385544321,136,3),
  (133229642664542915622258239849436771087929,136,3),
  (133229642664542915622258239849436771087879,137,5),
  (266459285329085831244516479698873542175147,137,3),
  (266459285329085831244516479698873542174839,138,3),
  (532918570658171662489032959397747084349595,138,3),
  (532918570658171662489032959397747084349183,139,3),
  (1065837141316343324978065918795494168698221,139,3),
  (1065837141316343324978065918795494168698099,140,3),
  (2131674282632686649956131837590988337396131,140,5),
  (2131674282632686649956131837590988337395849,141,5),
  (4263348565265373299912263675181976674791693,141,3),
  (4263348565265373299912263675181976674791239,142,5)]
set_option maxRecDepth 10000 in
private theorem ok3_265 : prothChain 1450742340797488321271648217523851235756778095753487069554640041817063492794974209 path3_265 = true := by decide +kernel

private def path3_280 : List (ℕ × ℕ × ℕ) := [
  (8526697130530746599824527350363953349582201,142,3),
  (8526697130530746599824527350363953349582065,143,3),
  (17053394261061493199649054700727906699163853,143,3),
  (17053394261061493199649054700727906699163435,144,11),
  (34106788522122986399298109401455813398326855,144,7),
  (34106788522122986399298109401455813398326693,145,5),
  (68213577044245972798596218802911626796653237,145,3),
  (68213577044245972798596218802911626796653097,146,3),
  (136427154088491945597192437605823253593305821,146,7),
  (136427154088491945597192437605823253593305695,147,13),
  (272854308176983891194384875211646507186611385,147,3),
  (272854308176983891194384875211646507186611009,148,29),
  (545708616353967782388769750423293014373221949,148,7),
  (545708616353967782388769750423293014373221733,149,5),
  (1091417232707935564777539500846586028746443323,149,3)]
set_option maxRecDepth 10000 in
private theorem ok3_280 : prothChain 47537925023252097311429368791821557292101416971622395230414883483464382061223411187713 path3_280 = true := by decide +kernel

private def path3_295 : List (ℕ × ℕ × ℕ) := [
  (1091417232707935564777539500846586028746443307,150,5),
  (2182834465415871129555079001693172057492886509,150,5),
  (2182834465415871129555079001693172057492886293,151,23),
  (4365668930831742259110158003386344114985772037,151,5),
  (4365668930831742259110158003386344114985771709,152,3),
  (8731337861663484518220316006772688229971543371,152,3),
  (8731337861663484518220316006772688229971542997,153,31),
  (17462675723326969036440632013545376459943085883,153,5),
  (17462675723326969036440632013545376459943085307,154,5),
  (34925351446653938072881264027090752919886170557,154,5),
  (34925351446653938072881264027090752919886170263,155,11),
  (69850702893307876145762528054181505839772340515,155,3),
  (69850702893307876145762528054181505839772339761,156,5),
  (139701405786615752291525056108363011679544679143,156,3),
  (139701405786615752291525056108363011679544679109,157,3)]
set_option maxRecDepth 10000 in
private theorem ok3_295 : prothChain 1557722727161924724700917556570408789347416723476583453612217724487393382416445061885591553 path3_295 = true := by decide +kernel

private def path3_310 : List (ℕ × ℕ × ℕ) := [
  (279402811573231504583050112216726023359089358009,157,5),
  (279402811573231504583050112216726023359089357709,158,5),
  (558805623146463009166100224433452046718178715397,158,5),
  (558805623146463009166100224433452046718178715277,159,5),
  (1117611246292926018332200448866904093436357430455,159,7),
  (1117611246292926018332200448866904093436357430379,160,3),
  (2235222492585852036664400897733808186872714860661,160,5),
  (2235222492585852036664400897733808186872714860493,161,5),
  (4470444985171704073328801795467616373745429720767,161,11),
  (4470444985171704073328801795467616373745429720701,162,13),
  (8940889970343408146657603590935232747490859441317,162,3),
  (8940889970343408146657603590935232747490859441183,163,19),
  (17881779940686816293315207181870465494981718882171,163,5),
  (17881779940686816293315207181870465494981718881895,164,11),
  (35763559881373632586630414363740930989963437763691,164,5)]
set_option maxRecDepth 10000 in
private theorem ok3_310 : prothChain 51043458323641949378999666493699155209336126994240449454876453590736682614270620060194067972097 path3_310 = true := by decide +kernel

private def path3_325 : List (ℕ × ℕ × ℕ) := [
  (35763559881373632586630414363740930989963437763667,165,7),
  (71527119762747265173260828727481861979926875527197,165,3),
  (71527119762747265173260828727481861979926875526757,166,3),
  (143054239525494530346521657454963723959853751053117,166,5),
  (143054239525494530346521657454963723959853751052973,167,11),
  (286108479050989060693043314909927447919707502105815,167,3),
  (286108479050989060693043314909927447919707502105735,168,3),
  (572216958101978121386086629819854895839415004210071,168,5),
  (572216958101978121386086629819854895839415004209147,169,13),
  (1144433916203956242772173259639709791678830008417973,169,5),
  (1144433916203956242772173259639709791678830008417901,170,7),
  (2288867832407912485544346519279419583357660016835297,170,3),
  (2288867832407912485544346519279419583357660016834923,171,13),
  (4577735664815824971088693038558839166715320033669583,171,3),
  (4577735664815824971088693038558839166715320033668391,172,5)]
set_option maxRecDepth 10000 in
private theorem ok3_325 : prothChain 1672592042349099397251061071665533917899526205221720841853521579309206811155572509719358342076301313 path3_325 = true := by decide +kernel

private def path3_340 : List (ℕ × ℕ × ℕ) := [
  (9155471329631649942177386077117678333430640067336389,172,7),
  (9155471329631649942177386077117678333430640067336179,173,5),
  (18310942659263299884354772154235356666861280134672257,173,3),
  (18310942659263299884354772154235356666861280134672139,174,5),
  (36621885318526599768709544308470713333722560269344251,174,7),
  (36621885318526599768709544308470713333722560269344231,175,3),
  (73243770637053199537419088616941426667445120538688131,175,3),
  (73243770637053199537419088616941426667445120538687985,176,3),
  (146487541274106399074838177233882853334890241077375905,176,3),
  (146487541274106399074838177233882853334890241077375679,177,3),
  (292975082548212798149676354467765706669780482154751305,177,7),
  (292975082548212798149676354467765706669780482154751137,178,5),
  (585950165096425596299352708935531413339560964309502027,178,3),
  (585950165096425596299352708935531413339560964309501563,179,7),
  (1171900330192851192598705417871062826679121928619002661,179,5)]
set_option maxRecDepth 10000 in
private theorem ok3_340 : prothChain 54807496043695289049122769196336215421731674691698965907742413706374185849967881724675806384457905078273 path3_340 = true := by decide +kernel

private def path3_355 : List (ℕ × ℕ × ℕ) := [
  (1171900330192851192598705417871062826679121928619002513,180,3),
  (2343800660385702385197410835742125653358243857238004631,180,3),
  (2343800660385702385197410835742125653358243857238004573,181,3),
  (4687601320771404770394821671484251306716487714476008835,181,7),
  (4687601320771404770394821671484251306716487714476008811,182,11),
  (9375202641542809540789643342968502613432975428952017555,182,3),
  (9375202641542809540789643342968502613432975428952017505,183,11),
  (18750405283085619081579286685937005226865950857904034561,183,3),
  (18750405283085619081579286685937005226865950857904034431,184,5),
  (37500810566171238163158573371874010453731901715808068733,184,5),
  (37500810566171238163158573371874010453731901715808068307,185,7),
  (75001621132342476326317146743748020907463803431616136459,185,3),
  (75001621132342476326317146743748020907463803431616136181,186,3),
  (150003242264684952652634293487496041814927606863232272351,186,3),
  (150003242264684952652634293487496041814927606863232272023,187,3)]
set_option maxRecDepth 10000 in
private theorem ok3_355 : prothChain 1795932030359807231561654901025545106939303516297430136197552217338688309612939955505401981846569205509390337 path3_355 = true := by decide +kernel

private def path3_370 : List (ℕ × ℕ × ℕ) := [
  (300006484529369905305268586974992083629855213726464544041,187,5),
  (300006484529369905305268586974992083629855213726464543863,188,3),
  (600012969058739810610537173949984167259710427452929087601,188,3),
  (600012969058739810610537173949984167259710427452929087569,189,5),
  (1200025938117479621221074347899968334519420854905858174727,189,17),
  (1200025938117479621221074347899968334519420854905858174601,190,11),
  (2400051876234959242442148695799936669038841709811716348929,190,5),
  (2400051876234959242442148695799936669038841709811716348905,191,7),
  (4800103752469918484884297391599873338077683419623432697625,191,3),
  (4800103752469918484884297391599873338077683419623432697305,192,3),
  (9600207504939836969768594783199746676155366839246865394495,192,13),
  (9600207504939836969768594783199746676155366839246865394487,193,3),
  (19200415009879673939537189566399493352310733678493730788709,193,3),
  (19200415009879673939537189566399493352310733678493730788629,194,3),
  (38400830019759347879074379132798986704621467356987461576665,194,3)]
set_option maxRecDepth 10000 in
private theorem ok3_370 : prothChain 58849100770830163363812307796805062064187097622034163795732483464285376799545717043388440367395369815768760844289 path3_370 = true := by decide +kernel

private def path3_385 : List (ℕ × ℕ × ℕ) := [
  (38400830019759347879074379132798986704621467356987461575761,195,3),
  (76801660039518695758148758265597973409242934713974923151517,195,5),
  (76801660039518695758148758265597973409242934713974923151385,196,13),
  (153603320079037391516297516531195946818485869427949846302575,196,7),
  (153603320079037391516297516531195946818485869427949846301513,197,5),
  (307206640158074783032595033062391893636971738855899692602987,197,7),
  (307206640158074783032595033062391893636971738855899692602485,198,3),
  (614413280316149566065190066124783787273943477711799385204731,198,3),
  (614413280316149566065190066124783787273943477711799385204531,199,5),
  (1228826560632299132130380132249567574547886955423598770408685,199,3),
  (1228826560632299132130380132249567574547886955423598770408515,200,3),
  (2457653121264598264260760264499135149095773910847197540816975,200,7),
  (2457653121264598264260760264499135149095773910847197540816817,201,3),
  (4915306242529196528521520528998270298191547821694395081633305,201,11),
  (4915306242529196528521520528998270298191547821694395081633017,202,5)]
set_option maxRecDepth 10000 in
private theorem ok3_385 : prothChain 1928367334058562793105401701885708273719282814878815476184138021793073175732965769221408726014535419111738075481374721 path3_385 = true := by decide +kernel

private def path3_400 : List (ℕ × ℕ × ℕ) := [
  (9830612485058393057043041057996540596383095643388790163265991,202,3),
  (9830612485058393057043041057996540596383095643388790163265981,203,3),
  (19661224970116786114086082115993081192766191286777580326531825,203,7),
  (19661224970116786114086082115993081192766191286777580326531321,204,5),
  (39322449940233572228172164231986162385532382573555160653062135,204,11),
  (39322449940233572228172164231986162385532382573555160653061793,205,5),
  (78644899880467144456344328463972324771064765147110321306123353,205,3),
  (78644899880467144456344328463972324771064765147110321306123315,206,3),
  (157289799760934288912688656927944649542129530294220642612246371,206,29),
  (157289799760934288912688656927944649542129530294220642612246201,207,3),
  (314579599521868577825377313855889299084259060588441285224492311,207,3),
  (314579599521868577825377313855889299084259060588441285224491959,208,7),
  (629159199043737155650754627711778598168518121176882570448983885,208,7),
  (629159199043737155650754627711778598168518121176882570448983567,209,7),
  (1258318398087474311301509255423557196337036242353765140897967087,209,3)]
set_option maxRecDepth 10000 in
private theorem ok3_400 : prothChain 63188740802430985604477802967390888713233459277949025521286519797434006417650350336111757868427846007139334553243417051137 path3_400 = true := by decide +kernel

private def path3_415 : List (ℕ × ℕ × ℕ) := [
  (1258318398087474311301509255423557196337036242353765140897966975,210,19),
  (2516636796174948622603018510847114392674072484707530281795933455,210,11),
  (2516636796174948622603018510847114392674072484707530281795933311,211,5),
  (5033273592349897245206037021694228785348144969415060563591866581,211,3),
  (5033273592349897245206037021694228785348144969415060563591866315,212,3),
  (10066547184699794490412074043388457570696289938830121127183732523,212,3),
  (10066547184699794490412074043388457570696289938830121127183731939,213,5),
  (20133094369399588980824148086776915141392579877660242254367463759,213,3),
  (20133094369399588980824148086776915141392579877660242254367462857,214,3),
  (40266188738799177961648296173553830282785159755320484508734925697,214,3),
  (40266188738799177961648296173553830282785159755320484508734925017,215,5),
  (80532377477598355923296592347107660565570319510640969017469849807,215,3),
  (80532377477598355923296592347107660565570319510640969017469849449,216,11),
  (161064754955196711846593184694215321131140639021281938034939698853,216,5),
  (161064754955196711846593184694215321131140639021281938034939698083,217,3)]
set_option maxRecDepth 10000 in
private theorem ok3_415 : prothChain 2070568658614058536287528647635464641355233993619833668281376376776237529660382336366359329341836304988358467453631870783193089 path3_415 = true := by decide +kernel

private def path3_430 : List (ℕ × ℕ × ℕ) := [
  (322129509910393423693186369388430642262281278042563876069879396117,217,3),
  (322129509910393423693186369388430642262281278042563876069879395957,218,5),
  (644259019820786847386372738776861284524562556085127752139758791281,218,13),
  (644259019820786847386372738776861284524562556085127752139758791137,219,5),
  (1288518039641573694772745477553722569049125112170255504279517581977,219,5),
  (1288518039641573694772745477553722569049125112170255504279517581265,220,3),
  (2577036079283147389545490955107445138098250224340511008559035162105,220,3),
  (2577036079283147389545490955107445138098250224340511008559035162059,221,3),
  (5154072158566294779090981910214890276196500448681022017118070324039,221,3),
  (5154072158566294779090981910214890276196500448681022017118070323141,222,7),
  (10308144317132589558181963820429780552393000897362044034236140646207,222,5),
  (10308144317132589558181963820429780552393000897362044034236140645083,223,3),
  (20616288634265179116363927640859561104786001794724088068472281289867,223,5),
  (20616288634265179116363927640859561104786001794724088068472281289789,224,11),
  (41232577268530358232727855281719122209572003589448176136944562579271,224,3)]
set_option maxRecDepth 10000 in
private theorem ok3_430 : prothChain 67848393805465470117069738725718905367928307502934709642244103600701711531818820359276385248261254863598807441120591021201741053953 path3_430 = true := by decide +kernel

private def path3_445 : List (ℕ × ℕ × ℕ) := [
  (41232577268530358232727855281719122209572003589448176136944562578663,225,5),
  (82465154537060716465455710563438244419144007178896352273889125156895,225,3),
  (82465154537060716465455710563438244419144007178896352273889125156825,226,11),
  (164930309074121432930911421126876488838288014357792704547778250312489,226,5),
  (164930309074121432930911421126876488838288014357792704547778250312237,227,5)]
set_option maxRecDepth 10000 in
private theorem ok3_445 : prothChain 2223256168217492524796141198564357091096274780256164565557054779779447707562161688349899351883923727235735481013527547829930752131203073 path3_445 = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem bound3 : (12.235210:ℝ) ≤ ((T 3 450 : ℝ)/2^451)*(1-(201:ℝ)/10000000000) := by
  have h0 : 29 ≤ T 3 0 := by change 29 ≤ start 3; rw [start3]
  have h1 := one_step h0 c1 (by decide)
  have h2 := one_step h1 c2 (by decide)
  have h3 := one_step h2 c3 (by decide)
  have h4 := one_step h3 c4 (by decide)
  have h5 := one_step h4 c5 (by decide)
  have h6 := one_step h5 c9 (by decide)
  have h7 := one_step h6 c11 (by decide)
  have h8 := one_step h7 c15 (by decide)
  have h9 := one_step h8 c16 (by decide)
  have h10 := one_step h9 c18 (by decide)
  have h11 := one_step h10 c20 (by decide)
  have h12 := one_step h11 c22 (by decide)
  have h13 := one_step h12 c25 (by decide)
  have h14 := one_step h13 c29 (by decide)
  have h15 := one_step h14 c32 (by decide)
  have h16 := one_step h15 c34 (by decide)
  have h17 := one_step h16 c38 (by decide)
  have h18 := one_step h17 c40 (by decide)
  have h19 := one_step h18 c41 (by decide)
  have h20 := one_step h19 c46 (by decide)
  have h21 := one_step h20 c49 (by decide)
  have h22 := one_step h21 c52 (by decide)
  have h23 := one_step h22 c56 (by decide)
  have h24 := one_step h23 c60 (by decide)
  have h25 := one_step h24 c65 (by decide)
  have h26 := one_step h25 c68 (by decide)
  have h27 := one_step h26 c72 (by decide)
  have h28 := one_step h27 c73 (by decide)
  have h29 := one_step h28 c79 (by decide)
  have h30 := one_step h29 c85 (by decide)
  have h31 := one_step h30 c89 (by decide)
  have h32 := one_step h31 c95 (by decide)
  have h33 := one_step h32 c99 (by decide)
  have h34 := one_step h33 c100 (by decide)
  have h35 := one_step h34 c104 (by decide)
  have h36 := one_step h35 c108 (by decide)
  have h37 := one_step h36 c112 (by decide)
  have h38 := one_step h37 c117 (by decide)
  have h39 := one_step h38 c122 (by decide)
  have h40 := one_step h39 c127 (by decide)
  have h41 := one_step h40 c134 (by decide)
  have h42 := one_step h41 c143 (by decide)
  have h43 := one_step h42 c148 (by decide)
  have h44 := one_step h43 c154 (by decide)
  have h45 := one_step h44 c161 (by decide)
  have h46 := one_step h45 c167 (by decide)
  have h47 := one_step h46 c172 (by decide)
  have h48 := one_step h47 c178 (by decide)
  have h49 := one_step h48 c183 (by decide)
  have h50 := one_step h49 c184 (by decide)
  have h51 := one_step h50 c192 (by decide)
  have h52 := one_step h51 c198 (by decide)
  have h53 := one_step h52 c203 (by decide)
  have h54 := one_step h53 c212 (by decide)
  have h55 := one_step h54 c218 (by decide)
  have h56 := one_step h55 c224 (by decide)
  have h57 := one_step h56 c233 (by decide)
  have h58 := one_step h57 c241 (by decide)
  have h59 := one_step h58 c248 (by decide)
  have h60 := one_step h59 c254 (by decide)
  have h61 := one_step h60 c261 (by decide)
  have h62 := one_step h61 c262 (by decide)
  have h63 := one_step h62 c268 (by decide)
  have h64 := one_step h63 c274 (by decide)
  have h65 := one_step h64 c281 (by decide)
  have h66 := one_step h65 c290 (by decide)
  have h67 := one_step h66 c297 (by decide)
  have h68 := one_step h67 c305 (by decide)
  have h69 := one_step h68 c312 (by decide)
  have h70 := one_step h69 c322 (by decide)
  have h71 := one_step h70 c331 (by decide)
  have h72 := one_step h71 c340 (by decide)
  have h73 := one_step h72 c344 (by decide)
  have h74 := one_step h73 c354 (by decide)
  have h75 := one_step h74 c364 (by decide)
  have h76 := one_step h75 c375 (by decide)
  have h77 := one_step h76 c384 (by decide)
  have h78 := one_step h77 c393 (by decide)
  have h79 := one_step h78 c403 (by decide)
  have h80 := one_step h79 c410 (by decide)
  have h81 := one_step h80 c419 (by decide)
  have h82 := one_step h81 c426 (by decide)
  have h83 := one_step h82 c436 (by decide)
  have h84 := one_step h83 c445 (by decide)
  have h85 := one_step h84 c454 (by decide)
  have h100 : 31019943455361442283788888440833 ≤ T 3 100 := extend h85 path3_85 ok3_85
  have h115 : 1016461507145255525307212053063139329 ≤ T 3 115 := extend h100 path3_100 ok3_100
  have h130 : 33307410666135728951005990466948022927361 ≤ T 3 130 := extend h115 path3_115 ok3_115
  have h145 : 1091417232707935564795792699264167552768540673 ≤ T 3 145 := extend h130 path3_130 ok3_130
  have h160 : 35763559881373632586631973798837928998052332306433 ≤ T 3 160 := extend h145 path3_145 ok3_145
  have h175 : 1171900330192851192598705678956727924696429542682656769 ≤ T 3 175 := extend h160 path3_160 ok3_160
  have h190 : 38400830019759347879074379209689933659997308694300083617793 ≤ T 3 190 := extend h175 path3_175 ok3_175
  have h205 : 1258318398087474311301509255449072966848160505943727438351564801 ≤ T 3 205 := extend h190 path3_190 ok3_190
  have h220 : 41232577268530358232727855281723531251474131838881302858882258829313 ≤ T 3 220 := extend h205 path3_205 ok3_205
  have h235 : 1351109091935202778570026361871372749887060740330323872370402003009929217 ≤ T 3 235 := extend h220 path3_220 ok3_220
  have h250 : 44273142724532724648182623825801124208493146744176981258152792608395073945601 ≤ T 3 250 := extend h235 path3_235 ok3_235
  have h265 : 1450742340797488321271648217523851235756778095753487069554640041817063492794974209 ≤ T 3 265 := extend h250 path3_250 ok3_250
  have h280 : 47537925023252097311429368791821557292101416971622395230414883483464382061223411187713 ≤ T 3 280 := extend h265 path3_265 ok3_265
  have h295 : 1557722727161924724700917556570408789347416723476583453612217724487393382416445061885591553 ≤ T 3 295 := extend h280 path3_280 ok3_280
  have h310 : 51043458323641949378999666493699155209336126994240449454876453590736682614270620060194067972097 ≤ T 3 310 := extend h295 path3_295 ok3_295
  have h325 : 1672592042349099397251061071665533917899526205221720841853521579309206811155572509719358342076301313 ≤ T 3 325 := extend h310 path3_310 ok3_310
  have h340 : 54807496043695289049122769196336215421731674691698965907742413706374185849967881724675806384457905078273 ≤ T 3 340 := extend h325 path3_325 ok3_325
  have h355 : 1795932030359807231561654901025545106939303516297430136197552217338688309612939955505401981846569205509390337 ≤ T 3 355 := extend h340 path3_340 ok3_340
  have h370 : 58849100770830163363812307796805062064187097622034163795732483464285376799545717043388440367395369815768760844289 ≤ T 3 370 := extend h355 path3_355 ok3_355
  have h385 : 1928367334058562793105401701885708273719282814878815476184138021793073175732965769221408726014535419111738075481374721 ≤ T 3 385 := extend h370 path3_370 ok3_370
  have h400 : 63188740802430985604477802967390888713233459277949025521286519797434006417650350336111757868427846007139334553243417051137 ≤ T 3 400 := extend h385 path3_385 ok3_385
  have h415 : 2070568658614058536287528647635464641355233993619833668281376376776237529660382336366359329341836304988358467453631870783193089 ≤ T 3 415 := extend h400 path3_400 ok3_400
  have h430 : 67848393805465470117069738725718905367928307502934709642244103600701711531818820359276385248261254863598807441120591021201741053953 ≤ T 3 430 := extend h415 path3_415 ok3_415
  have h445 : 2223256168217492524796141198564357091096274780256164565557054779779447707562161688349899351883923727235735481013527547829930752131203073 ≤ T 3 445 := extend h430 path3_430 ok3_430
  have h450 : 71144197382959760793476518354059426915080792968197266097825752950851528858058307609840762906257012873541627568176015053503236886151299073 ≤ T 3 450 := extend h445 path3_445 ok3_445
  have hr : (71144197382959760793476518354059426915080792968197266097825752950851528858058307609840762906257012873541627568176015053503236886151299073:ℝ) ≤ (T 3 450 : ℝ) := by exact_mod_cast h450
  calc (12.235210:ℝ) ≤ ((71144197382959760793476518354059426915080792968197266097825752950851528858058307609840762906257012873541627568176015053503236886151299073:ℝ)/2^451)*(1-(201:ℝ)/10000000000) := by
         rw [show (451:ℕ) = 225+226 by decide, pow_add]
         norm_num
       _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr (by positivity)) (by norm_num)

end DoubleLower
#print axioms DoubleLower.bound3
