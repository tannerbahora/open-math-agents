import Mathlib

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

theorem cert13 : Nat.Prime 13 :=
  checked (a := 2) (fs := [(2, 2), (3, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert17 : Nat.Prime 17 :=
  checked (a := 3) (fs := [(2, 4)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_nil _⟩) (by rfl)

theorem cert19 : Nat.Prime 19 :=
  checked (a := 2) (fs := [(2, 1), (3, 2)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_nil _⟩⟩) (by rfl)

theorem cert31 : Nat.Prime 31 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (5, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert43 : Nat.Prime 43 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (7, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert79 : Nat.Prime 79 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (13, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert13, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert239 : Nat.Prime 239 :=
  checked (a := 7) (fs := [(2, 1), (7, 1), (17, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert7, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert373 : Nat.Prime 373 :=
  checked (a := 2) (fs := [(2, 2), (3, 1), (31, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert31, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert4903 : Nat.Prime 4903 :=
  checked (a := 3) (fs := [(2, 1), (3, 1), (19, 1), (43, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert43, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert28349 : Nat.Prime 28349 :=
  checked (a := 2) (fs := [(2, 2), (19, 1), (373, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert19, List.forall_mem_cons.mpr ⟨cert373, List.forall_mem_nil _⟩⟩⟩) (by rfl)

theorem cert185147087 : Nat.Prime 185147087 :=
  checked (a := 5) (fs := [(2, 1), (79, 1), (239, 1), (4903, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert79, List.forall_mem_cons.mpr ⟨cert239, List.forall_mem_cons.mpr ⟨cert4903, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert52487347693631 : Nat.Prime 52487347693631 :=
  checked (a := 11) (fs := [(2, 1), (5, 1), (28349, 1), (185147087, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert28349, List.forall_mem_cons.mpr ⟨cert185147087, List.forall_mem_nil _⟩⟩⟩⟩) (by rfl)

theorem cert786981863344307854432974931262177281 : Nat.Prime 786981863344307854432974931262177281 :=
  checked (a := 13) (fs := [(2, 60), (3, 2), (5, 1), (17, 2), (52487347693631, 1)]) (by decide)
    (List.forall_mem_cons.mpr ⟨cert2, List.forall_mem_cons.mpr ⟨cert3, List.forall_mem_cons.mpr ⟨cert5, List.forall_mem_cons.mpr ⟨cert17, List.forall_mem_cons.mpr ⟨cert52487347693631, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by rfl)

#print axioms cert786981863344307854432974931262177281
end PrimePathCheck
