module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Residues.RelabelingData
import Erdos361.UpperBound.Rows.Row10.ShortProfile
import Erdos361.UpperBound.Rows.Row10.ShortResidues
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The short-prefix range of the order-five comparison -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361.Row10

open Certificates.Residues

/-- The appropriate closed strip has the same conductor ceiling as the short-prefix bound. -/
private theorem strip_for_cutoff {d : ℕ} {c : ℝ} (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22)
    (h9 : 9 ≤ d → 3 / 8 < c) (h10 : 10 ≤ d → 2 / 5 < c) :
    ∃ j : ℕ, j ≤ 2 ∧ (9 ≤ d → 1 ≤ j) ∧ (10 ≤ d → 2 ≤ j) ∧
      (endpoints j).1.1.val ≤ c ∧ c ≤ (endpoints j).2.1.val ∧ ceiling d j c = shortCeiling c d := by
  rcases le_or_gt c (3 / 8) with hc | hc
  · refine ⟨0, by decide, fun hd => by linarith [h9 hd], fun hd => by linarith [h10 hd],
      ?_, ?_, ?_⟩
    · simpa [endpoints, Certificates.NQ.val_ofFrac] using hcl
    · simpa [endpoints, Certificates.NQ.val_ofFrac] using hc
    · by_cases hd : d = 4
      · have hA : shortCutoff c = 1 / 8 := min_eq_left (by linarith)
        norm_num [ceiling, shortCeiling, hd, hA]
      · simp [ceiling, shortCeiling, hd]
  · rcases le_or_gt c (2 / 5) with hc' | hc'
    · refine ⟨1, by decide, fun _ => le_rfl, fun hd => by linarith [h10 hd], ?_, ?_, ?_⟩
      · simpa [endpoints, Certificates.NQ.val_ofFrac] using hc.le
      · simpa [endpoints, Certificates.NQ.val_ofFrac] using hc'
      · by_cases hd : d = 4
        · have hA : shortCutoff c = 1 / 2 - c := min_eq_right (by linarith)
          norm_num [ceiling, shortCeiling, hd, hA]
          linarith
        · simp [ceiling, shortCeiling, hd]
    · refine ⟨2, by decide, fun _ => by decide, fun _ => le_rfl, ?_, ?_, ?_⟩
      · simpa [endpoints, Certificates.NQ.val_ofFrac] using hc'.le
      · simpa [endpoints, Certificates.NQ.val_ofFrac] using hch
      · by_cases hd : d = 4
        · have hA : shortCutoff c = 1 / 2 - c := min_eq_right (by linarith)
          norm_num [ceiling, shortCeiling, hd, hA]
          linarith
        · simp [ceiling, shortCeiling, hd]

/-- The short-prefix ceiling is nonnegative at all admissible orders. -/
private theorem shortCeiling_nonneg {c : ℝ} {d : ℕ} (hch : c ≤ 9 / 22) (hd12 : d < 12) :
    0 ≤ shortCeiling c d := by
  have hA : 0 ≤ shortCutoff c := le_min (by norm_num) (by linarith)
  have hd : (d : ℝ) ≤ 12 := by exact_mod_cast hd12.le
  unfold shortCeiling
  split <;> (try split) <;> linarith

/-- The supported classes of a short-residue profile fit a certified closed strip. -/
private theorem bound_short_residue_profile {d r : ℕ} [NeZero d] {c m : ℝ}
    {μ z : ZMod d → ℝ} (hdata : ShortResidueData d c (shortCeiling c d) m (r : ZMod d) μ z)
    (hd4 : 4 ≤ d) (hd12 : d < 12) (hd6 : ¬ d ∣ 6) (hr0 : 0 < r) (hrd : r < d)
    (hr6 : d.gcd 6 ∣ r) (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22)
    (h9 : 9 ≤ d → 3 / 8 < c) (h10 : 10 ≤ d → 2 / 5 < c) : m ≤ ramp c := by
  classical
  obtain ⟨b, u, v, hallowed, huv, hur⟩ :=
    relabelingsOK_sound shortTargetRelabelings_ok hd4 hd12 hd6 hr0 hrd hr6
  obtain ⟨j, hj, hj9, hj10, hjlo, hjhi, hjC⟩ := strip_for_cutoff hcl hch h9 h10
  let f (k : ℕ) : ZMod d := (u.val : ZMod d) * (k : ZMod d)
  let zz (k : ℕ) : ℝ := z (f k)
  let w := c - μ 0
  let J := (Finset.range d).filter (fun i => 0 < i ∧ 0 < μ (f i))
  have hmod1 : (1 : ℕ) % d = 1 := Nat.mod_eq_of_lt (by omega)
  have huv' : (u.val : ZMod d) * (v.val : ZMod d) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (huv.trans hmod1.symm)
  have hfb : f b.val = (r : ZMod d) := by
    change (u.val : ZMod d) * (b.val : ZMod d) = r
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hur.trans (Nat.mod_eq_of_lt hrd).symm)
  have hf0 : f 0 = 0 := by simp [f]
  have hzero : 0 ∉ J := by simp [J]
  have hJ (i : ℕ) (hi : i ∈ J) : i < d ∧ 0 < i ∧ 0 < μ (f i) := by
    simpa [J] using hi
  have hfadd (k l : ℕ) : f (k + l) = f k + f l := by simp [f, mul_add]
  have hfmod {k : ℕ} (hk : k % d = b.val) : f k = (r : ZMod d) := by
    have hk' : (k : ZMod d) = b.val :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (hk.trans (Nat.mod_eq_of_lt b.isLt).symm)
    exact (congrArg ((u.val : ZMod d) * ·) hk').trans hfb
  have h_fiber_sum : (∑ i ∈ Finset.range d, μ (f i)) = ∑ t : ZMod d, μ t := by
    refine Finset.sum_bij (fun i _ => f i) (fun i _ => Finset.mem_univ (f i))
      (fun i hi k hk heq => ?_) (fun t _ => ?_) (fun _ _ => rfl)
    · have heq' := congrArg ((v.val : ZMod d) * ·) heq
      simp only [f, ← mul_assoc, mul_comm (v.val : ZMod d) (u.val : ZMod d), huv', one_mul] at heq'
      simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
        using (ZMod.natCast_eq_natCast_iff' _ _ _).mp heq'
    · let i := ((v.val : ZMod d) * t).val
      refine ⟨i, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      change (u.val : ZMod d) * (((v.val : ZMod d) * t).val : ZMod d) = t
      rw [ZMod.natCast_zmod_val, ← mul_assoc, huv', one_mul]
  have hsub : insert 0 J ⊆ Finset.range d := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (hJ i hi).1
  have hsupport : (∑ i ∈ insert 0 J, μ (f i)) = ∑ i ∈ Finset.range d, μ (f i) := by
    refine Finset.sum_subset hsub (fun i hi hnot => ?_)
    have hi' : 0 < i := by
      by_contra! h
      exfalso
      exact hnot (by simp [show i = 0 by omega])
    have hμ : ¬ 0 < μ (f i) := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi, hi', h⟩))
    exact le_antisymm (le_of_not_gt hμ) (hdata.mass_nonneg _)
  have hmass : (d : ℝ) * m = μ 0 + ∑ i ∈ J, μ (f i) := by
    rw [hdata.total, ← h_fiber_sum, ← hsupport, Finset.sum_insert hzero, hf0]
  have hsite : (∑ i ∈ J, μ (f i)) ≤ ∑ i ∈ J, (c - zz i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hh := hdata.packing (f i)
    dsimp [zz]
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsite
  have hwords (rs : List ℕ) : (rs.map f).sum = f rs.sum := by
    induction rs with
    | nil => simpa only [List.map_nil, List.sum_nil] using hf0.symm
    | cons i is ih => simp only [List.map_cons, List.sum_cons, ih, hfadd]
  have hcap := cap (d := d) (b := b.val) (strip := j) (E := J) (c := c) (w := w) (z := zz)
    ⟨hallowed.1, hj, hj9, hj10⟩ hjlo hjhi
    (fun i hi => ⟨(hJ i hi).2.1, (hJ i hi).1, fun h => by
      have hpos := (hJ i hi).2.2
      rw [h, hfb, hdata.target_absent] at hpos
      exact lt_irrefl 0 hpos⟩)
    (fun i hi k hk heq => hdata.pairs_miss (f i) (f k) (hJ i hi).2.2 (hJ k hk).2.2
      ((hfadd i k).symm.trans (hfmod heq)))
    ⟨by dsimp [w]; linarith [hdata.packing 0, hdata.first_nonneg 0],
      by dsimp [w]; linarith [hdata.mass_nonneg 0]⟩
    (fun i _ => ⟨hdata.first_nonneg (f i), by dsimp [zz]; linarith [hdata.packing (f i), hdata.mass_nonneg (f i)]⟩)
    (fun rs hrs htarget _ => by
      have h := hdata.word_bounds (rs.map f)
        (fun v hv => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv; exact (hJ i (hrs i hi)).2.2)
        ((hwords rs).trans (hfmod htarget))
      simpa only [List.map_map, hjC, Function.comp_def, zz, w] using h)
  have hz : (d : ℝ) * m ≤ (d : ℝ) * ramp c := by dsimp [w] at hcap; linarith
  exact le_of_mul_le_mul_left hz (by exact_mod_cast (show 0 < d by omega))

/-- On the middle cutoff band, a dense short prefix gives a conductor and the exact
residue certificate excludes fixed excess over the order-five ramp. -/
theorem row10_short_scaled {c : ℝ} (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22) :
    ScaledPrefixBound 6 c (2 / 5 * c - 1 / 20) 0 c := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ _ hex
  have hex' : ramp c < P c := by unfold ramp; linarith
  have hmass : shortMass c < P (shortCutoff c) := by
    have h := shortPrefix_excess hP hS hcl hch (show (2 * c - 1 / 4) / 5 < P c from hex')
    unfold shortMass
    linarith
  obtain ⟨d, hd4, hd12, hd6, hndvd, h9, h10, hCc, hC2c, hC⟩ := shortPrefix_conductor
    hP (hS.mono fun _ h => h.1) hcl hch hmass
  let _ : NeZero d := ⟨by omega⟩
  have hd : 0 < d := by omega
  obtain ⟨r, -, htarget⟩ := Shared.boundedEventuallyConst U (· % d) (d - 1)
    (Eventually.of_forall fun n => by have := Nat.mod_lt n hd; omega)
  have hlabel : ∀ᶠ n in (U : Filter ℕ), ((n : ℕ) : ZMod d) = r := htarget.mono fun n hn => by
    rw [← hn, ZMod.natCast_mod]
  obtain ⟨n, hn6, hnd, hnr⟩ := (hS.and (hndvd.and htarget)).exists
  have hr0 : 0 < r := by
    by_contra! h
    apply hnd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hrd : r < d := hnr ▸ Nat.mod_lt n hd
  have hr6 : d.gcd 6 ∣ r := hnr ▸ (Nat.dvd_mod_iff (Nat.gcd_dvd_left d 6)).mpr
    ((Nat.gcd_dvd_right d 6).trans hn6.1)
  obtain ⟨μ, z, hdata⟩ := exists_short_residue_data hP hlabel (shortCeiling_nonneg hch hd12) hCc hC2c hC
  exact (not_le.mpr hex') (bound_short_residue_profile hdata hd4 hd12 hd6 hr0 hrd hr6 hcl hch h9 h10)

end Erdos361.Row10
