module

public import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
public import Erdos361.Certificates.A15Powers.Supports
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Geometric tails for the pure powers of one projected prefix -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.A15

open Shared Certificates Certificates.A15Powers

private theorem sumFinset_constant {d : ℕ} (Q : Finset (ZMod d)) (k : ℕ) :
    sumFinset (fun _ : Fin k => Q) = k • Q := by
  induction k with
  | zero => rfl
  | succ k hk =>
    change sumFinset (fun _ : Fin k => Q) + Q = (k + 1) • Q
    rw [hk, add_nsmul, one_nsmul]

private theorem sumFinset_pairs {d : ℕ} (Q : Finset (ZMod d)) (k : ℕ) :
    sumFinset (fun _ : Fin (k * 2) => Q) =
      sumFinset (fun _ : Fin k => Q + Q) := by
  rw [sumFinset_constant, sumFinset_constant, mul_nsmul, two_nsmul, nsmul_add]

private theorem profileTail_weaken {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {d : ℕ} {v r : ZMod d} {H H' : ℝ} (h : ProfileTail U S v r H) (hle : H ≤ H') :
    ProfileTail U S v r H' := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz hz'
  exact hn z hz ((mul_le_mul_of_nonneg_right (add_le_add hle (le_refl ε)) (Nat.cast_nonneg n)).trans hz')

private theorem profileTail_add_input {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {d : ℕ} {Q : Finset (ZMod d)} {r q : ZMod d} {H t c : ℝ}
    (hQ : ∀ᶠ n : ℕ in U, d ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) = Q)
    (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t)) (ht : t ≤ c) (hH : 0 ≤ H)
    (hq : q ∈ Q) (hr : ProfileTail U S (1 : ZMod d) r H) :
    ProfileTail U S (1 : ZMod d) (r + q) (H + c) := by
  classical
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  have hc : t < c + ε / 2 := by linarith
  filter_upwards [hr (ε / 2) he, hQ, hT.eventually (gt_mem_nhds hc),
    hl (eventually_gt_atTop 0)] with n htail hQn hTn hn z hz hz'
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqm : q ∈ (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) :=
    hQn.2 ▸ hq
  obtain ⟨q', hq', hqeq⟩ := Finset.mem_image.mp hqm
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq'
  obtain ⟨hwT, hwS⟩ := Finset.mem_filter.mp hw
  have hwT' : (w : ℝ) ≤ T n := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hwT))
  have hwq : (w : ZMod d) = q := by rwa [ZMod.cast_natCast hQn.1 w] at hqeq
  have hwlim := hwT'.trans_lt ((div_lt_iff₀ hn').mp hTn)
  have hnonneg : 0 ≤ (H + ε / 2) * (n : ℝ) :=
    mul_nonneg (by linarith only [hH, hε]) hn'.le
  have hwle' : (w : ℝ) ≤ z := by nlinarith only [hwlim, hz', hnonneg]
  have hwle : w ≤ z := by exact_mod_cast hwle'
  have hrest : z - w ∈ S n := by
    apply htail
    · rw [one_mul, Nat.cast_sub hwle, hwq]
      simpa only [one_mul, add_sub_cancel_right] using congrArg (· - q) hz
    · rw [Nat.cast_sub hwle]
      nlinarith only [hwlim, hz']
  simpa [Nat.sub_add_cancel hwle] using (S n).add_mem hrest hwS

/-- Every label in a pure power has a tail. Pair grouping supplies the shortened
height when its span covers a period. An odd-length word adds one prefix representative. -/
theorem pure_profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z rate cap saving : ℝ} {d h : ℕ} {Q : Finset (ZMod d)}
    (hd : 0 < d) (hh : 2 ≤ h) (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ d ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) = Q)
    (hrank : 2 * (Q.card : ℝ) - 1 ≤ rate * d) (hviol : rate * a < z + z)
    (ht : t ≤ cap) (hbase : 0 ≤ 2 * cap - saving * a)
    (hsave : saving = 0 ∨
      (saving = 2 - (2 * (Q.card : ℝ) - rate * d) ∧
        1 ≤ 2 * ((h / 2 : ℕ) : ℝ) * (1 - (2 * (Q.card : ℝ) - rate * d))))
    {r : ZMod d} (hr : r ∈ sumFinset (fun _ : Fin h => Q)) :
    ProfileTail U S (1 : ZMod d) r ((h : ℝ) * cap - ((h / 2 : ℕ) : ℝ) * saving * a) := by
  let k := h / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hfix : ∀ᶠ n : ℕ in U, 0 < x n ∧ d ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) = Q ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod d) = Q :=
    hQ.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2, hn.2.2⟩
  have htail {p : ZMod d} (hp : p ∈ sumFinset (fun _ : Fin k => Q + Q)) :
      ProfileTail U S (1 : ZMod d) p ((k : ℝ) * (2 * cap - saving * a)) := by
    have hpair := repeated_core_profile_tails hd hx hl hT hT hz hz hfix
      (by linarith only [hrank]) hviol hk hp
    have ht' : t + t ≤ 2 * cap := by linarith only [ht]
    rcases hsave with hsave | ⟨hsave, hfits⟩
    · rw [hsave, zero_mul, sub_zero]
      exact profileTail_weaken hpair.1 (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg k))
    · have hfits' : 1 ≤ 2 * (k : ℝ) * (1 - ((Q.card : ℝ) + Q.card - rate * d)) := by
        dsimp [k]
        linarith only [hfits]
      apply profileTail_weaken (hpair.2 hfits')
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
      rw [hsave]
      linarith only [ht]
  have hdecomp : h = k * 2 ∨ h = k * 2 + 1 := by dsimp [k]; omega
  rcases hdecomp with he | ho
  · rw [he, sumFinset_pairs] at hr
    have he' : (h : ℝ) = (k : ℝ) * 2 := by exact_mod_cast he
    change ProfileTail U S (1 : ZMod d) r ((h : ℝ) * cap - (k : ℝ) * saving * a)
    rw [he', show (k : ℝ) * 2 * cap - (k : ℝ) * saving * a =
      (k : ℝ) * (2 * cap - saving * a) by ring]
    exact htail hr
  · rw [ho] at hr
    change r ∈ sumFinset (fun _ : Fin (k * 2) => Q) + Q at hr
    rw [sumFinset_pairs] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hr
    have ht' := profileTail_add_input (hQ.mono fun _ hn => hn.2) hl hT ht
      (mul_nonneg (Nat.cast_nonneg k) hbase) hq (htail hp)
    have ho' : (h : ℝ) = (k : ℝ) * 2 + 1 := by exact_mod_cast ho
    change ProfileTail U S (1 : ZMod d) (p + q) ((h : ℝ) * cap - (k : ℝ) * saving * a)
    rw [ho', show ((k : ℝ) * 2 + 1) * cap - (k : ℝ) * saving * a =
      (k : ℝ) * (2 * cap - saving * a) + cap by ring]
    exact ht'

/-- A kernel list power lifts to the pointwise quotient power under the given
label normalization. -/
theorem power_list_lifts {d : ℕ} {Q : Finset (ZMod d)} {v : ZMod d} {core : List ℕ}
    (hc : ∀ j ∈ core, ∃ p ∈ Q, v * p = (j : ZMod d)) (h : ℕ) :
    ∀ j ∈ power d core h, ∃ p ∈ sumFinset (fun _ : Fin h => Q), v * p = (j : ZMod d) := by
  induction h with
  | zero =>
    intro j hj
    have : j = 0 := by simpa [power] using hj
    subst j
    exact ⟨0, by simp [sumFinset], by simp⟩
  | succ h ih =>
    intro j hj
    simp only [power, List.mem_eraseDups, List.mem_flatMap, List.mem_map, Nat.add_eq] at hj
    obtain ⟨i, hi, a, ha, rfl⟩ := hj
    obtain ⟨p, hp, hpi⟩ := ih i hi
    obtain ⟨q, hq, hqa⟩ := hc a ha
    exact ⟨p + q, Finset.mem_add.mpr ⟨p, hp, q, hq, rfl⟩,
      by
        rw [mul_add, hpi, hqa, ← Nat.cast_add]
        exact (ZMod.natCast_mod (i + a) d).symm⟩

/-- The arithmetic heights in an eightfold gate bound the corresponding
physical tails when the pair occupancy and scale satisfy the gate parameters. -/
theorem eight_gate_profile_tails {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {x T : ℕ → ℕ} {a t z rate : ℝ} {g : Gate} {Q : Finset (ZMod g.order)}
    {v : ZMod g.order} {core : List ℕ} (hd : 0 < g.order) (hv : IsUnit v)
    (hx : IsActualPeriod U S x a) (hl : (U : Filter ℕ) ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hz : Tendsto (fun n => ((rowResidues (S n) (x n) (T n)).card : ℝ) / n) U (𝓝 z))
    (hQ : ∀ᶠ n : ℕ in U, 0 < x n ∧ g.order ∣ x n ∧
      (rowResidues (S n) (x n) (T n)).image (ZMod.cast : ZMod (x n) → ZMod g.order) = Q)
    (hc : ∀ j ∈ core, ∃ p ∈ Q, v * p = (j : ZMod g.order))
    (hviol : rate * a < z + z) (hbudget : 8 * t ≤ 1 + a)
    (hlo : (g.scaleLo.val : ℝ) ≤ a) (hhi : a ≤ (g.scaleHi.val : ℝ))
    (hhi' : (g.scaleHi.val : ℝ) ≤ 1 / 7) (harity : g.arity = 8) (hbudgetOnly : g.fixedSample = none)
    (hpair : (g.pair.val : ℝ) = 2 - (2 * (Q.card : ℝ) - rate * g.order))
    (hp₁ : 1 ≤ (g.pair.val : ℝ)) (hp₂ : (g.pair.val : ℝ) ≤ 2) :
    ∀ h, 2 ≤ h → ∀ j ∈ power g.order core h,
      ProfileTail U S v (j : ZMod g.order) (height g h).val := by
  intro h hh j hj
  obtain ⟨r, hr, hvr⟩ := power_list_lifts hc h j hj
  let k := h / 2
  let p : ℝ := g.pair.val
  let cap := (1 + a) / 8
  have hk : 1 ≤ (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k by dsimp [k]; omega)
  have hsize : (h : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    exact_mod_cast (show h ≤ 2 * k + 1 by dsimp [k]; omega)
  have ht : t ≤ cap := by dsimp [cap]; linarith only [hbudget]
  have hpos := hx.pos
  have hbase : 0 ≤ 2 * cap - p * a := by
    dsimp [cap, p]
    have hm := mul_le_mul_of_nonneg_right hp₂ hpos.le
    linarith only [hhi, hhi', hm]
  have hrank : 2 * (Q.card : ℝ) - 1 ≤ rate * g.order := by linarith only [hpair, hp₁]
  have hnonneg : 0 ≤ 2 * cap - 0 * a := by
    dsimp [cap]
    linarith only [hpos]
  let test := NQ.le (NQ.ofNat 1) (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2)))
  have htransport {H : ℝ} (hr' : ProfileTail U S (1 : ZMod g.order) r H)
      (hH : H ≤ (height g h).val) : ProfileTail U S v (j : ZMod g.order) (height g h).val := by
    have htr := profileTail_weaken hr' hH
    intro ε hε
    filter_upwards [htr ε hε] with n hn y hy hy'
    apply hn y _ hy'
    rw [one_mul]
    apply hv.mul_left_cancel
    rwa [hvr]
  by_cases htest : test = true
  · have htest' := (NQ.le_iff _ _).mp htest
    have htest'' : 1 ≤ (k : ℝ) * max (2 * p - 2) 0 := by
      simpa [p, NQ.val_ofNat, NQ.val_nsmul, NQ.val_tsub, Rat.cast_max] using
        (show ((NQ.ofNat 1).val : ℝ) ≤
          (NQ.nsmul k (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))).val from by
          exact_mod_cast htest')
    rw [max_eq_left (by dsimp [p]; linarith only [hp₁])] at htest''
    have hfit : 1 ≤ 2 * (k : ℝ) * (1 - (2 * (Q.card : ℝ) - rate * g.order)) := by
      dsimp [p] at htest''
      nlinarith only [htest'', congrArg (fun q : ℝ => 2 * (k : ℝ) * q) hpair]
    have htail := pure_profile_tail hd hh hx hl hT hz hQ hrank hviol ht hbase
      (Or.inr ⟨hpair, hfit⟩) hr
    have hp : 1 ≤ p := hp₁
    have hmul := mul_le_mul_of_nonneg_left hp (show 0 ≤ (k : ℝ) by linarith only [hk])
    have hslope : (h : ℝ) / 8 - (k : ℝ) * p ≤ 0 := by linarith only [hsize, hk, hmul]
    have hcmp := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hlo)
    change NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true at htest
    have hheight : (height g h).val =
        max ((h : ℝ) * (1 + g.scaleLo.val) / 8 - (k : ℝ) * (p * g.scaleLo.val)) 0 := by
      change _ = max ((h : ℝ) * (1 + g.scaleLo.val) / 8 -
        ((Nat.div h 2 : ℕ) : ℝ) * (p * g.scaleLo.val)) 0
      unfold height
      rw [ite_eq_left htest, hbudgetOnly, harity]
      norm_num [p, NQ.val_tsub, NQ.val_divNat, NQ.val_nsmul, NQ.val_add,
        NQ.val_mul, NQ.val_ofNat, Rat.cast_max]
    apply htransport htail
    rw [hheight]
    apply le_max_of_le_left
    change (h : ℝ) * cap - (k : ℝ) * p * a ≤ _
    dsimp [cap]
    nlinarith only [hcmp]
  · change ¬ (NQ.le (NQ.ofNat 1) (NQ.nsmul (Nat.div h 2)
      (NQ.tsub (NQ.nsmul 2 g.pair) (NQ.ofNat 2))) = true) at htest
    have htail := pure_profile_tail hd hh hx hl hT hz hQ hrank hviol ht hnonneg (Or.inl rfl) hr
    have hheight : (height g h).val = (h : ℝ) * (1 + g.scaleHi.val) / 8 := by
      unfold height
      rw [ite_eq_right htest, hbudgetOnly, harity]
      norm_num [NQ.val_divNat, NQ.val_nsmul, NQ.val_add, NQ.val_ofNat]
    apply htransport htail
    rw [hheight]
    simp only [mul_zero, zero_mul, sub_zero]
    dsimp [cap]
    have hm := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) h)
    linarith only [hm]

end Erdos361.A15
