module

public import Erdos361.Exact.FifthProfileData
import Erdos361.Exact.FifthProfileTopsKneser
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Outer.LowBands.Physical
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Zero-height tails from density at every small scale -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense

/-- Count the rows in the submonoid of multiples of `k`. Enough members force
a subgroup of index at most `m` after `2 (m + 1)` additions. -/
private theorem fifth_profile_tiny_finite {S : AddSubmonoid ℕ} {n Y k m : ℕ}
    (hn : n ∉ S) (hx : 0 < leastPositive S) (hxy : leastPositive S ≤ Y)
    (hkx : k ∣ leastPositive S) (hbudget : 2 * (m + 1) * Y ≤ n)
    (hmass : Y < (m + 1) * (labelMembers S Y k 0).card) :
    ∃ e ∈ Finset.Icc 1 m, k ∣ e ∧ e ∣ leastPositive S ∧ ¬ e ∣ n ∧
      ∀ z : ℕ, e ∣ z → 2 * (m + 1) * Y ≤ z → z ∈ S := by
  classical
  let T : AddSubmonoid ℕ := {
    carrier := {z | z ∈ S ∧ k ∣ z}
    zero_mem' := ⟨S.zero_mem, dvd_zero _⟩
    add_mem' := fun hy hz => ⟨S.add_mem hy.1 hz.1, dvd_add hy.2 hz.2⟩ }
  set x := leastPositive S
  let : NeZero x := ⟨hx.ne'⟩
  have hxT : x ∈ T := ⟨leastPositive_mem hx, hkx⟩
  have hmin (y : ℕ) (hy : y ∈ T) (hp : 0 < y) : x ≤ y := by
    change leastPositive S ≤ y
    unfold leastPositive
    exact Nat.sInf_le ⟨hp, hy.1⟩
  have hcount : (labelMembers S Y k 0).card = semigroupPrefixCard T Y := by
    unfold semigroupPrefixCard
    apply congrArg Finset.card
    ext y
    simp only [mem_labelMembers, Finset.mem_filter, Finset.mem_Icc, ZMod.natCast_eq_zero_iff]
    exact and_assoc.symm
  let A := rowResidues T x Y
  have hrows : semigroupPrefixCard T Y ≤ Y / x * A.card := by
    rw [semigroupPrefixCard_eq_sum_rowResidues hxT hx hmin Y]
    have hle (i : ℕ) (_ : i ∈ Finset.range (Y / x)) :
        (rowResidues T x (Y - i * x)).card ≤ A.card :=
      Finset.card_le_card (rowResidues_mono _ _ (Nat.sub_le _ _))
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using Finset.sum_le_sum hle
  have hdense : x < (m + 1) * A.card := by
    rw [hcount] at hmass
    apply (Nat.mul_lt_mul_left (hx.trans_le hxy)).mp
    calc
      Y * x = x * Y := Nat.mul_comm _ _
      _ < x * ((m + 1) * semigroupPrefixCard T Y) := Nat.mul_lt_mul_of_pos_left hmass hx
      _ ≤ x * ((m + 1) * (Y / x * A.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrows)
      _ = Y / x * x * ((m + 1) * A.card) := by ac_rfl
      _ ≤ Y * ((m + 1) * A.card) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  set h := 2 * (m + 1)
  have hzero : (0 : ZMod x) ∈ A := zero_mem_rowResidues T x Y
  have hmiss : ¬ WordSum A h (n : ZMod x) := by
    rw [← mem_sumFinset_iff_wordSum hzero]
    exact natCast_notMem_sumFinset_rowResidues hxT (fun hnT => hn hnT.1) (by omega)
  have hlarge : 2 * x < h * A.card := by
    rw [show h = 2 * (m + 1) from rfl, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hdense (by decide)
  obtain ⟨e, he, hex, hen, hsize, -, hker⟩ :=
    fifth_profile_tops_small hx (by omega) hzero hmiss hlarge
  have hem : e ≤ m := by
    by_contra hr
    exact (not_le_of_gt hdense) ((Nat.mul_le_mul_right _ (show m + 1 ≤ e by omega)).trans hsize)
  have htail (z : ℕ) (hz : e ∣ z) (hl : h * Y ≤ z) : z ∈ T := by
    by_contra hnot
    have hw := hker (z : ZMod x) (by rw [ZMod.cast_natCast hex, ZMod.natCast_eq_zero_iff]; exact hz)
    exact natCast_notMem_sumFinset_rowResidues hxT hnot (by omega : h * Y < z + x)
      ((mem_sumFinset_iff_wordSum hzero).mpr hw)
  have hke : k ∣ e := by
    have hp : e + h * Y * x ∈ T := htail _ (dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hex _))
      ((Nat.le_mul_of_pos_right _ hx).trans (Nat.le_add_left _ _))
    simpa using Nat.dvd_sub hp.2 (dvd_mul_of_dvd_right hkx (h * Y))
  have hnot : ¬ e ∣ n := fun h => hen (by rw [ZMod.cast_natCast hex, ZMod.natCast_eq_zero_iff]; exact h)
  exact ⟨e, Finset.mem_Icc.mpr ⟨he, hem⟩, hke, hex, hnot, fun z hz hl => (htail z hz hl).1⟩

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ} {d : ℕ}

/-- Apply the finite count at a fixed cutoff small enough to fit the desired slack. -/
private theorem fifth_profile_tiny_scale (D : FifthProfileData U S P a s)
    {k m : ℕ} (hk : 0 < k) (ha : a = 0)
    (hdiv : ∀ᶠ n in U, k ∣ leastPositive (S n))
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ 4 / 21 →
      ∃ μ z : ZMod k → ℝ, LabelProfile U S t k μ z ∧ k * t ≤ m * μ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ e ∈ Finset.Icc 1 m, ∀ᶠ n in U, k ∣ e ∧ e ∣ leastPositive (S n) ∧ ¬ e ∣ n ∧
      ∀ y : ℕ, e ∣ y → ε * n ≤ y → y ∈ S n := by
  let h := 2 * (m + 1)
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (by unfold h; omega)
  let t := min (4 / 21) (min 1 ε / (h : ℝ))
  have ht : 0 < t := by unfold t; positivity
  have hcost : (h : ℝ) * t ≤ min 1 ε := (le_div_iff₀' hh).mp (min_le_right _ _)
  obtain ⟨μ, z, hL, hμ⟩ := hsmall t ht (min_le_left _ _)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < μ 0 := pos_of_mul_pos_right ((mul_pos hk' ht).trans_le hμ) (Nat.cast_nonneg _)
  have hrate : (k : ℝ) * t / (m + 1) < μ 0 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
    linarith
  have hevent : ∀ᶠ n in U, ∃ e ∈ Finset.Icc 1 m,
      k ∣ e ∧ e ∣ leastPositive (S n) ∧ ¬ e ∣ n ∧
      ∀ y : ℕ, e ∣ y → ε * n ≤ y → y ∈ S n := by
    filter_upwards [D.hx, D.hP.omits, hdiv, D.hP.le_atTop (eventually_gt_atTop 0),
      D.hP.scale.eventually (gt_mem_nhds (show a < t by rw [ha]; exact ht)),
      (hL.mass 0).eventually (lt_mem_nhds hrate)] with n hx hn hkn hn0 hxt hcount
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    let Y := ⌊t * n⌋₊
    have hY : (Y : ℝ) ≤ t * n := Nat.floor_le (by positivity)
    have hxY : leastPositive (S n) ≤ Y := Nat.le_floor ((div_lt_iff₀ hn').mp hxt).le
    have hlen : (↑(h * Y) : ℝ) ≤ min 1 ε * n := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hY hh.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcost hn'.le)
    have hbudget : h * Y ≤ n := by
      have hle := hlen.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)
      rw [one_mul] at hle
      exact_mod_cast hle
    have hmass : Y < (m + 1) * (labelMembers (S n) Y k 0).card := by
      have hraw := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1) hn').mp hcount
      have hlt : (Y : ℝ) < ((m : ℝ) + 1) * (labelMembers (S n) Y k 0).card := by
        apply hY.trans_lt
        apply (mul_lt_mul_iff_right₀ hk').mp
        unfold Y
        linarith only [hraw]
      exact_mod_cast hlt
    obtain ⟨e, he, hke, hex, hen, ht⟩ := fifth_profile_tiny_finite (m := m) hn hx hxY hkn hbudget hmass
    refine ⟨e, he, hke, hex, hen, fun y hy hy' => ht y hy ?_⟩
    have hle := hlen.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le).trans hy')
    exact_mod_cast hle
  obtain ⟨e, he, hev⟩ := (frequently_exists_finset _).mp hevent.frequently
  exact ⟨e, he, hev.eventually⟩

/-- A fixed index occurs for arbitrarily small positive slacks. -/
private theorem fifth_profile_tiny_tail (D : FifthProfileData U S P a s)
    {k m : ℕ} (hk : 0 < k) (ha : a = 0)
    (hdiv : ∀ᶠ n in U, k ∣ leastPositive (S n))
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ 4 / 21 →
      ∃ μ z : ZMod k → ℝ, LabelProfile U S t k μ z ∧ k * t ≤ m * μ 0) :
    ∃ e : ℕ, 0 < e ∧ e ≤ m ∧ k ∣ e ∧
      (∀ᶠ n in U, e ∣ leastPositive (S n) ∧ ¬ e ∣ n) ∧ LabelTail U S e 0 0 := by
  have hfreq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ e ∈ Finset.Icc 1 m,
      ∀ᶠ n in U, k ∣ e ∧ e ∣ leastPositive (S n) ∧ ¬ e ∣ n ∧
        ∀ y : ℕ, e ∣ y → ε * n ≤ y → y ∈ S n := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    exact fifth_profile_tiny_scale D hk ha hdiv hsmall hε
  obtain ⟨e, he, hgood⟩ := (frequently_exists_finset _).mp hfreq.frequently
  obtain ⟨δ, hfirst⟩ := hgood.exists
  obtain ⟨-, hke, -⟩ := hfirst.exists
  obtain ⟨he0, hem⟩ := Finset.mem_Icc.mp he
  refine ⟨e, he0, hem, hke, hfirst.mono fun _ hn => ⟨hn.2.1, hn.2.2.1⟩, ?_⟩
  intro ε hε
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < ε := nhdsWithin_le_nhds (gt_mem_nhds hε)
  obtain ⟨t, ht, hle⟩ := (hgood.and_eventually hlt).exists
  filter_upwards [ht] with n hn
  intro y hy hy'
  rw [zero_add] at hy'
  exact hn.2.2.2 y ((ZMod.natCast_eq_zero_iff _ _).mp hy)
    ((mul_le_mul_of_nonneg_right hle.le (Nat.cast_nonneg n)).trans hy')

/-- Density at least `1/d` near zero forces a zero-height tail of order at most `d`. -/
theorem fifth_profile_tops_tiny (D : FifthProfileData U S P a s) (hd : 16 ≤ d)
    (ha : a = 0) (hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 4 / 21 → t / d ≤ P t) :
    ∃ e : ℕ, 0 < e ∧ e ≤ d ∧ (∀ᶠ n in U, e ∣ leastPositive (S n) ∧ ¬ e ∣ n) ∧
      LabelTail U S e 0 0 := by
  have hm (t : ℝ) (ht : 0 < t) (hu : t ≤ 4 / 21) :
      ∃ μ z : ZMod 1 → ℝ, LabelProfile U S t 1 μ z ∧ (1 : ℕ) * t ≤ d * μ 0 := by
    obtain ⟨μ, z, hL⟩ := exists_labelProfile U (S := S) ht.le 1
    have hsum := sum_labelMass D.hP.toIsProfile hL
    rw [show (Finset.univ : Finset (ZMod 1)) = {0} by decide, Finset.sum_singleton,
      Nat.cast_one, one_mul] at hsum
    refine ⟨μ, z, hL, ?_⟩
    rw [Nat.cast_one, one_mul, hsum]
    exact (div_le_iff₀' (by exact_mod_cast (show 0 < d by omega) : (0 : ℝ) < d)).mp
      (hsmall t ht.le hu)
  obtain ⟨e, he, hem, -, hev, htail⟩ := fifth_profile_tiny_tail D (by decide : 0 < 1) ha
    (Eventually.of_forall fun _ => one_dvd _) hm
  exact ⟨e, he, hem, hev, htail⟩

/-- Half-density within the multiples of `d` leaves just the orders `d` and `2d`. -/
theorem fifth_profile_tops_tiny_double (D : FifthProfileData U S P a s) (hd : 16 ≤ d)
    (ha : a = 0) (hdiv : ∀ᶠ n in U, d ∣ leastPositive (S n))
    (hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 4 / 21 → ∀ μ z : ZMod d → ℝ,
      LabelProfile U S t d μ z → t / 2 ≤ μ 0) :
    ∃ e : ℕ, (e = d ∨ e = 2 * d) ∧
      (∀ᶠ n in U, e ∣ leastPositive (S n) ∧ ¬ e ∣ n) ∧ LabelTail U S e 0 0 := by
  have hd0 : 0 < d := by omega
  let : NeZero d := ⟨hd0.ne'⟩
  have hm (t : ℝ) (ht : 0 < t) (hu : t ≤ 4 / 21) :
      ∃ μ z : ZMod d → ℝ, LabelProfile U S t d μ z ∧ d * t ≤ (↑(2 * d) : ℝ) * μ 0 := by
    obtain ⟨μ, z, hL⟩ := exists_labelProfile U (S := S) ht.le d
    refine ⟨μ, z, hL, ?_⟩
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (hsmall t ht.le hu μ z hL)
      (Nat.cast_nonneg (α := ℝ) d)]
  obtain ⟨e, he, hem, hde, hev, htail⟩ :=
    fifth_profile_tiny_tail D (m := 2 * d) hd0 ha hdiv hm
  refine ⟨e, ?_, hev, htail⟩
  obtain ⟨j, rfl⟩ := hde
  have hj : j ≤ 2 := (Nat.mul_le_mul_left_iff hd0).mp (by rwa [Nat.mul_comm d 2])
  have hj0 : j ≠ 0 := by rintro rfl; simp at he
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact .inl (Nat.mul_one _)
  · exact .inr (Nat.mul_comm _ _)

end Erdos361.Reciprocal
