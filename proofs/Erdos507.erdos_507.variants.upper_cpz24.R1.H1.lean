import OMAReductions.R_Erdos507_erdos_507_variants_upper_cpz24_R1

/-! Pack pairs in cells of a square grid. A cell can have at most one point
left over after pairing, giving the required number of disjoint pairs. -/

namespace OMA.HeilbronnPacking

open Filter
open scoped EuclideanGeometry

private theorem extend_injective {X : Type*} {m : ℕ} (p : Fin m × Bool ↪ X)
    {a b : X} (hab : a ≠ b) (ha : ∀ u, p u ≠ a) (hb : ∀ u, p u ≠ b) :
    Function.Injective (fun u : Fin (m + 1) × Bool =>
      Fin.cases (motive := fun _ => Bool → X) (fun s => cond s b a) (fun j s => p (j, s)) u.1 u.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cases_zero, Fin.cases_succ] at h
  · cases s <;> cases t <;> simp_all
  · cases s
    · exact ((ha _) h.symm).elim
    · exact ((hb _) h.symm).elim
  · cases t
    · exact ((ha _) h).elim
    · exact ((hb _) h).elim
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (p.injective h)
    rfl

/-- If at most c colors occur, one can form m monochromatic disjoint pairs
whenever there are at least c + 2m points. -/
private theorem pair_by_color {X Y : Type*} (f : X → Y) (T : Finset Y) (m : ℕ)
    (S : Finset X) (hmap : Set.MapsTo f (S : Set X) T) (hsize : T.card + 2*m ≤ S.card) :
    ∃ p : (Fin m × Bool) ↪ X, (∀ u, p u ∈ S) ∧
      ∀ i, f (p (i, true)) = f (p (i, false)) := by
  classical
  induction m generalizing S with
  | zero =>
    exact ⟨⟨fun u => Fin.elim0 u.1, fun u => Fin.elim0 u.1⟩,
      fun u => Fin.elim0 u.1, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨a, ha, b, hb, hab, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (show T.card < S.card by omega) hmap
    have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    let R := (S.erase a).erase b
    have hsub : R ⊆ S := fun _ hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
    have hr : T.card + 2*m ≤ R.card := by
      dsimp only [R]
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
      omega
    obtain ⟨q, hq, hc⟩ := ih R (fun _ hx => hmap (hsub hx)) hr
    have hqa : ∀ u, q u ≠ a := fun u =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hq u))).1
    have hqb : ∀ u, q u ≠ b := fun u => (Finset.mem_erase.mp (hq u)).1
    refine ⟨⟨_, extend_injective q hab hqa hqb⟩, ?_, ?_⟩
    · rintro ⟨i, s⟩
      cases i using Fin.cases with
      | zero => cases s <;> assumption
      | succ j => exact hsub (hq (j, s))
    · intro i
      cases i using Fin.cases with
      | zero => exact heq.symm
      | succ j => exact hc j

theorem packing : OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1.H1 := by
  classical
  refine ⟨12, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
  intro S hcard hdisk
  let k := (n / 4).sqrt
  have hk : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkk : k*k ≤ n / 4 := Nat.sqrt_le _
  have hnext : n / 4 < (k+1)^2 := Nat.lt_succ_sqrt' _
  have hn4 : n < 4*((k+1)^2) := by omega
  have hs : (k+1)^2 ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega) 2
  have hsq : n ≤ (4*k)^2 := by nlinarith
  have hroot : Real.sqrt (n : ℝ) ≤ 4 * (k : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by exact_mod_cast hsq⟩
  let sc (p : ℝ²) (d : Fin 2) := (p d + 1) * (k : ℝ) / 3
  let cell (p : ℝ²) := (⌊sc p 0⌋₊, ⌊sc p 1⌋₊)
  let cells := Finset.range k ×ˢ Finset.range k
  have hsc {p : ℝ²} (hp : p ∈ S) (d : Fin 2) : 0 ≤ sc p d ∧ sc p d < k := by
    have hnorm : ‖p‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hdisk hp
    have hcoord : |p d| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p d).trans hnorm
    have h := abs_le.mp hcoord
    dsimp only [sc]
    constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ p d + 1) hkR.le,
      mul_nonneg (by linarith : 0 ≤ 1 - p d) hkR.le]
  have hmap : Set.MapsTo cell (S : Set ℝ²) cells := by
    intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ((Nat.floor_lt (hsc hp 0).1).mpr (hsc hp 0).2),
       Finset.mem_range.mpr ((Nat.floor_lt (hsc hp 1).1).mpr (hsc hp 1).2)⟩
  have hsize : cells.card + 2 * (n/8) ≤ S.card := by
    simp only [cells, Finset.card_product, Finset.card_range, hcard]
    omega
  obtain ⟨p, hmem, hcolor⟩ := pair_by_color cell cells (n/8) S hmap hsize
  refine ⟨p, hmem, ?_⟩
  intro j d
  have hsame : ⌊sc (p (j,true)) d⌋₊ = ⌊sc (p (j,false)) d⌋₊ := by
    fin_cases d
    · exact congrArg Prod.fst (hcolor j)
    · exact congrArg Prod.snd (hcolor j)
  have floorBounds (u : Fin (n/8) × Bool) :=
    (Nat.floor_eq_iff (hsc (hmem u) d).1).mp (rfl : ⌊sc (p u) d⌋₊ = ⌊sc (p u) d⌋₊)
  have u := floorBounds (j, true)
  have v := floorBounds (j, false)
  rw [hsame] at u
  have hwidth : |p (j,true) d - p (j,false) d| ≤ 3 / (k : ℝ) := by
    rw [abs_le, ← neg_div, div_le_iff₀ hkR, le_div_iff₀ hkR]
    dsimp only [sc] at u v
    constructor <;> nlinarith
  apply hwidth.trans
  rw [← Real.sqrt_eq_rpow, div_le_div_iff₀ hkR (Real.sqrt_pos.2 hnR)]
  linarith

end OMA.HeilbronnPacking

theorem OMA.solution : OMA.R_Erdos507_erdos_507_variants_upper_cpz24_R1.H1 :=
  OMA.HeilbronnPacking.packing
