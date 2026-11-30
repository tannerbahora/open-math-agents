import OMAReductions.R_oeis_a325480_R1

/-! Global maxima for runs of three and four consecutive integers in A325480.
An admissible interval of length n ≥ 3 contains two entries whose prime
factors are all at most n. For lengths three and four, powers of 2 and 3
classify the possibilities at distances one, two and three. This proves the
maximal starting values 16 and 24 for all positive integers. The membership
certificates for those values are from the merged reduction by @TunaTuskW.
The remaining hypotheses consider consecutive smooth entries in larger runs. -/

namespace OMA.R_oeis_a325480_R1_H2_R1

open OMA.S_oeis_a325480

/-- Two neighboring entries of the interval have only small prime divisors. -/
def H1 : Prop :=
  let smooth := fun n x : ℕ => ∀ p : ℕ, p.Prime → p ∣ x → p ≤ n
  ∀ k m u : ℕ, 2 ≤ k → k < 18 → m ∈ S (k+3) → u+1 < k+3 →
    smooth (k+3) (m+u) → smooth (k+3) (m+(u+1)) → m ≤ terms.getD k 0

/-- Two successive smooth entries have at least one intervening entry.
Every such intervening entry supplies a prime divisor greater than the length. -/
def H2 : Prop :=
  let smooth := fun n x : ℕ => ∀ p : ℕ, p.Prime → p ∣ x → p ≤ n
  ∀ k m u v : ℕ, 2 ≤ k → k < 18 → m ∈ S (k+3) → u+1 < v → v < k+3 →
    smooth (k+3) (m+u) → smooth (k+3) (m+v) →
    (∀ j : ℕ, u < j → j < v → ∃ p : ℕ, p.Prime ∧ p ∣ m+j ∧ k+3 < p) →
    m ≤ terms.getD k 0

section Proofs

private theorem smooth_dvd {a b : ℕ} (h : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ a → primeDivisor ≤ 3)) (d : b ∣ a) : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ b → primeDivisor ≤ 3) :=
  fun p hp hd => h p hp (dvd_trans hd d)

private theorem small_divisor {x : ℕ} (big : 1 < x) (sm : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ x → primeDivisor ≤ 3)) : 2 ∣ x ∨ 3 ∣ x := by
  have p := Nat.minFac_prime (show x ≠ 1 by omega)
  have d := Nat.minFac_dvd x
  have hi := sm _ p d
  have lo := p.two_le
  rcases (show x.minFac = 2 ∨ x.minFac = 3 by omega) with h | h
  · exact Or.inl (h ▸ d)
  · exact Or.inr (h ▸ d)

private theorem pure {x p : ℕ} (pos : 0 < x)
    (support : ∀ q : ℕ, q.Prime → q ∣ x → q = p) : ∃ a : ℕ, x = p^a := by
  refine ⟨x.factorization p, Nat.eq_pow_of_factorization_eq_single (by omega) ?_⟩
  ext q
  by_cases eq : p = q
  · subst q; simp
  · rw [Finsupp.single_apply, if_neg eq]
    by_cases prime : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun d => eq (support q prime d).symm)
    · exact Nat.factorization_eq_zero_of_not_prime _ prime

private theorem pure_two {x : ℕ} (pos : 0 < x) (sm : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ x → primeDivisor ≤ 3)) (not3 : ¬ 3 ∣ x) :
    ∃ a : ℕ, x = 2^a := by
  apply pure pos
  intro q prime d
  have := sm q prime d
  have := prime.two_le
  rcases (show q = 2 ∨ q = 3 by omega) with e | rfl
  · exact e
  · contradiction

private theorem pure_three {x : ℕ} (pos : 0 < x) (sm : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ x → primeDivisor ≤ 3)) (not2 : ¬ 2 ∣ x) :
    ∃ b : ℕ, x = 3^b := by
  apply pure pos
  intro q prime d
  have := sm q prime d
  have := prime.two_le
  rcases (show q = 3 ∨ q = 2 by omega) with e | rfl
  · exact e
  · contradiction

private theorem mod9 (b : ℕ) : 9^b % 8 = 1 := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem mod3pow (b : ℕ) : 3^b % 8 = 1 ∨ 3^b % 8 = 3 := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide

private theorem two_mod4 {a : ℕ} (h : 2^a % 4 = 2) : 2^a = 2 := by
  by_cases small : a < 2
  · interval_cases a <;> norm_num at *
  · have d : 4 ∣ 2^a := (Nat.pow_dvd_pow 2 (show 2 ≤ a by omega))
    omega

private theorem power_neighbors {a b : ℕ} (eq : 2^a+1 = 3^b) : 2^a ≤ 8 := by
  by_cases small : a < 3
  · interval_cases a <;> decide
  have eight : 8 ∣ 2^a := Nat.pow_dvd_pow 2 (show 3 ≤ a by omega)
  obtain ⟨r,br | br⟩ := Nat.even_or_odd' b
  · let z : ℕ := 3^r
    have zp : 0 < z := by dsimp [z]; positivity
    have esq : 3^b = z^2 := by rw [br,Nat.mul_comm, pow_mul]
    have odd : z%2=1 := by have := mod3pow r; dsimp [z]; omega
    have add : z-1+1=z := by omega
    have product : (z-1)*(z+1) = 2^a := by nlinarith [eq, esq, add]
    have dl : z-1 ∣ 2^a := ⟨z+1,product.symm⟩
    have dr : z+1 ∣ 2^a := ⟨z-1,by rw [← product, Nat.mul_comm]⟩
    obtain ⟨u,_,hu⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp dl
    obtain ⟨v,_,hv⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp dr
    have alt : (z-1)%4=2 ∨ (z+1)%4=2 := by omega
    have bound : z ≤ 3 := by
      rcases alt with h | h
      · rw [hu] at h; have := two_mod4 h; omega
      · rw [hv] at h; have := two_mod4 h; omega
    interval_cases z <;> norm_num at esq <;> omega
  · have residue : 3^b%8=3 := by
      rw [br,pow_succ,pow_mul,Nat.mul_mod]
      change ((9^r%8) * (3%8))%8 = 3
      rw [mod9]
    omega

theorem consecutive {x : ℕ} (pos : 0 < x) (s : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ x → primeDivisor ≤ 3)) (t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (x+1) → primeDivisor ≤ 3)) : x ≤ 8 := by
  by_contra! large
  by_cases even : 2 ∣ x
  · have not2 : ¬ 2 ∣ x+1 := by omega
    have three : 3 ∣ x+1 := (small_divisor (by omega) t).resolve_left not2
    obtain ⟨a,ha⟩ := pure_two pos s (by omega)
    obtain ⟨b,hb⟩ := pure_three (by omega) t not2
    have := power_neighbors (a:=a) (b:=b) (by omega)
    omega
  · have three : 3 ∣ x := (small_divisor (by omega) s).resolve_left even
    obtain ⟨b,hb⟩ := pure_three pos s even
    obtain ⟨a,ha⟩ := pure_two (by omega) t (by omega)
    have a3 : 3 ≤ a := by
      by_contra! small
      interval_cases a <;> norm_num at ha <;> omega
    have eight : 8 ∣ 2^a := Nat.pow_dvd_pow 2 a3
    have := mod3pow b
    omega

theorem distance_two {x : ℕ} (_pos : 0 < x) (s : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ x → primeDivisor ≤ 3)) (t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (x+2) → primeDivisor ≤ 3)) : x ≤ 16 := by
  by_contra! large
  by_cases h : 2 ∣ x
  · obtain ⟨u,hu⟩ := h
    have su : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ u → primeDivisor ≤ 3) := smooth_dvd s ⟨2, by omega⟩
    have tu : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (u+1) → primeDivisor ≤ 3) := smooth_dvd t ⟨2, by omega⟩
    have := consecutive (by omega) su tu
    omega
  · have d := (small_divisor (by omega) s).resolve_left h
    have e := (small_divisor (by omega) t).resolve_left (show ¬ 2 ∣ x+2 by omega)
    omega

theorem distance_three {x : ℕ} (_pos : 0 < x) (s : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ x → primeDivisor ≤ 3)) (t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (x+3) → primeDivisor ≤ 3)) : x ≤ 24 := by
  by_contra! large
  by_cases h : 3 ∣ x
  · obtain ⟨u,hu⟩ := h
    have su : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ u → primeDivisor ≤ 3) := smooth_dvd s ⟨3, by omega⟩
    have tu : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (u+1) → primeDivisor ≤ 3) := smooth_dvd t ⟨3, by omega⟩
    have := consecutive (by omega) su tu
    omega
  · have d := (small_divisor (by omega) s).resolve_right h
    have e := (small_divisor (by omega) t).resolve_right (show ¬ 3 ∣ x+3 by omega)
    omega

/-- Every admissible run of length at least three has two distinct entries
having no prime factor greater than the length of the run. -/
theorem two_smooth_entries {m n : ℕ} (hn : 3 ≤ n) (run : m ∈ S n) :
    ∃ i j : ℕ, i < j ∧ j < n ∧ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i) → primeDivisor ≤ n) ∧ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+j) → primeDivisor ≤ n) := by
  classical
  obtain ⟨mpos, card_le⟩ := run
  let bad := (Finset.range n).filter (fun i => ¬ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i) → primeDivisor ≤ n))
  let good := Finset.range n \ bad
  have witness (i : ℕ) (h : ¬ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i) → primeDivisor ≤ n)) : ∃ p : ℕ, p.Prime ∧ p ∣ m+i ∧ n < p := by
    by_contra! absent
    apply h
    intro p hp d
    exact absent p hp d
  let pick := fun i => if h : ¬ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i) → primeDivisor ≤ n) then (witness i h).choose else 0
  have spec (i : ℕ) (h : i ∈ bad) : (pick i).Prime ∧ pick i ∣ m+i ∧ n < pick i := by
    have neg := (Finset.mem_filter.mp h).2
    simpa only [pick, dif_pos neg] using (witness i neg).choose_spec
  have below {i : ℕ} (h : i ∈ bad) : i < n := Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have inj : Set.InjOn pick (bad : Set ℕ) := by
    intro i hi j hj same
    have si := spec i hi
    have sj := spec j hj
    rw [← same] at sj
    have il := below hi
    have jl := below hj
    by_contra neq
    rcases lt_or_gt_of_ne neq with h | h
    · have d := Nat.dvd_sub sj.2.1 si.2.1
      have := Nat.le_of_dvd (show 0 < m+j-(m+i) by omega) d
      omega
    · have d := Nat.dvd_sub si.2.1 sj.2.1
      have := Nat.le_of_dvd (show 0 < m+i-(m+j) by omega) d
      omega
  let all := (∏ k ∈ Finset.range n, (m+k)).primeFactors
  have locate {i p : ℕ} (hi : i < n) (hp : p.Prime) (hd : p ∣ m+i) : p ∈ all := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp, hd.trans (Finset.dvd_prod_of_mem (fun k => m+k) (Finset.mem_range.mpr hi)), ?_⟩
    exact (Finset.prod_pos (fun k (_ : k ∈ Finset.range n) => show 0 < m+k by omega)).ne'
  have two : 2 ∈ all := by
    by_cases d : 2 ∣ m
    · exact locate (i:=0) (by omega) (by decide) (by simpa using d)
    · exact locate (i:=1) (by omega) (by decide) (by omega)
  have three : 3 ∈ all := by
    by_cases d : 3 ∣ m
    · exact locate (i:=0) (by omega) (by decide) (by simpa using d)
    by_cases e : 3 ∣ m+1
    · exact locate (i:=1) (by omega) (by decide) e
    · exact locate (i:=2) (by omega) (by decide) (by omega)
  have dis : Disjoint ({2,3} : Finset ℕ) (bad.image pick) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    have h := (spec i hi).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have sub : ({2,3} : Finset ℕ) ∪ bad.image pick ⊆ all := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact two
      · exact three
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact locate (below hi) (spec i hi).1 (spec i hi).2.1
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn inj] at count
  have both : ({2,3} : Finset ℕ).card = 2 := by decide
  change all.card ≤ n at card_le
  have partition : good.card + bad.card = n := by
    simpa only [good,Finset.card_range] using Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.range n) : bad ⊆ Finset.range n)
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp (show 1 < good.card by omega)
  have good_spec {k : ℕ} (hk : k ∈ good) : k < n ∧ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+k) → primeDivisor ≤ n) := by
    obtain ⟨hkn,hkb⟩ := Finset.mem_sdiff.mp hk
    refine ⟨Finset.mem_range.mp hkn, ?_⟩
    by_contra h
    exact hkb (Finset.mem_filter.mpr ⟨hkn,h⟩)
  rcases lt_or_gt_of_ne diff with h | h
  · exact ⟨i,j,h,(good_spec hj).1,(good_spec hi).2,(good_spec hj).2⟩
  · exact ⟨j,i,h,(good_spec hi).1,(good_spec hj).2,(good_spec hi).2⟩

private theorem smooth_four {n : ℕ} (h : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ n → primeDivisor ≤ 4)) : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ n → primeDivisor ≤ 3) := by
  intro p hp hd
  have le := h p hp hd
  have ne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  omega

theorem max3 {m : ℕ} (run : m ∈ S 3) : m ≤ 16 := by
  obtain ⟨i,j,lt,up,si,sj⟩ := two_smooth_entries (by decide) run
  have xi : 0 < m+i := by have := run.1; omega
  change (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i) → primeDivisor ≤ 3) at si
  change (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+j) → primeDivisor ≤ 3) at sj
  rcases (show j = i+1 ∨ j = i+2 by omega) with h | h
  · have t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i+1) → primeDivisor ≤ 3) := by simpa only [h,Nat.add_assoc] using sj
    have := consecutive xi si t
    omega
  · have t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i+2) → primeDivisor ≤ 3) := by simpa only [h,Nat.add_assoc] using sj
    have := distance_two xi si t
    omega

theorem max4 {m : ℕ} (run : m ∈ S 4) : m ≤ 24 := by
  obtain ⟨i,j,lt,up,si,sj⟩ := two_smooth_entries (by decide) run
  have xi : 0 < m+i := by have := run.1; omega
  have si' := smooth_four si
  have sj' := smooth_four sj
  rcases (show j = i+1 ∨ j = i+2 ∨ j = i+3 by omega) with h | h | h
  · have t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i+1) → primeDivisor ≤ 3) := by simpa only [h,Nat.add_assoc] using sj'
    have := consecutive xi si' t
    omega
  · have t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i+2) → primeDivisor ≤ 3) := by simpa only [h,Nat.add_assoc] using sj'
    have := distance_two xi si' t
    omega
  · have t : (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+i+3) → primeDivisor ≤ 3) := by simpa only [h,Nat.add_assoc] using sj'
    have := distance_three xi si' t
    omega

theorem main : H1 → H2 → OMA.R_oeis_a325480_R1.H2 := by
  intro adjacent separated k hk m run
  by_cases small : k < 2
  · interval_cases k
    · change m ≤ 16
      exact max3 run
    · change m ≤ 24
      exact max4 run
  obtain ⟨u,v,huv,hv,su,sv⟩ := two_smooth_entries (by omega) run
  let acceptable := fun j : ℕ => u < j ∧ j < k+3 ∧ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+j) → primeDivisor ≤ (k+3))
  have existsNext : ∃ j : ℕ, acceptable j := ⟨v,huv,hv,sv⟩
  classical
  let next := Nat.find existsNext
  have found : u < next ∧ next < k+3 ∧ (∀ primeDivisor : ℕ, primeDivisor.Prime → primeDivisor ∣ (m+next) → primeDivisor ≤ (k+3)) := Nat.find_spec existsNext
  by_cases touch : next = u+1
  · exact adjacent k m u (by omega) hk run (by omega) su (touch ▸ found.2.2)
  apply separated k m u next (by omega) hk run (by omega) found.2.1 su found.2.2
  intro j hjlow hjhigh
  by_contra! noLarge
  apply Nat.find_min existsNext (m:=j) hjhigh
  exact ⟨hjlow,lt_trans hjhigh found.2.1,fun p hp dp => noLarge p hp dp⟩

end Proofs

end OMA.R_oeis_a325480_R1_H2_R1
