import Mathlib

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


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

theorem lastProth : Nat.Prime 71144197382959760793476518354059426915080792968197266097825752950851528858058307609840762906257012873541627568176015053503236886151299073 := PrimePathCheck.checkedProth (164930309074121432930911421126876488838288014357792704547778250312237,227,5) (by rfl)
#print axioms lastProth
