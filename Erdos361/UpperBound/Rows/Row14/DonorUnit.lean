module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.UnitOne
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row14.Donor
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Row 14 near one half: the unit donor

On multiples of
30 with `37/84 ≤ s₀ ≤ 11/24` and the gates of `Row14.heavyDonor`, a donor of Lev type `(1,1)` with
span `w` and mass `p > W/4` cannot coexist with excess at `s₀`. The sevenfold block forces
`5w + 2p ≤ 3W`, the reflected fourfold block bounds the top member of the prefix through `s₀`,
and the translated fivefold block gives `P(c - 2a) ≤ 3W/7` at `c = 1 - s₀ - a`. Two saturated
triples at the period `x_n` bound `P(c) ≤ 3/28 ≤ s₀ - 1/3`: a saturated triple would put the
donor in one class modulo its index `e`, and `e ∤ 30` gives `e > 1`. The last step reflects the
donor in `n - M_n` or uses the shell gap. This is `A5.unitOne` with the cutoff `37/84` replaced
by any `s₀` and `420 ∣ n` by `30 ∣ n`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row14

open Shared A5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s₀ : ℝ}

/-- **A saturated triple at the least member on multiples of 30.** If no modulus above `1` puts
the prefix through `c n` in the class of `x_n`, three cutoffs with `∑ t < 1 + a` and
`c < 1 - ∑ t + 2a` have window masses of width `a` at most `a` in all: otherwise every member
below `(1 - ∑ t + 2a + e δ) n - o(n)` would be zero modulo the index `e`, which does not divide
30. -/
theorem windowSum_le_thirty (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (ha : 0 < a) {c : ℝ} (hac : a < c) (hc1 : c ≤ 1)
    (hgcd : ∀ᶠ n in U, ∀ e : ℕ, (∀ z ∈ S n, 0 < z → z ≤ ⌊c * n⌋₊ →
      (z : ZMod e) = leastPositive (S n)) → e = 1)
    {t₀ t₁ t₂ : ℝ} (h₀ : 0 ≤ t₀) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (hbud : t₀ + t₁ + t₂ < 1 + a)
    (hgap : c < 1 - (t₀ + t₁ + t₂) + 2 * a) :
    windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ ≤ a := by
  classical
  by_contra! hgt
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  set t : Fin 3 → ℝ := ![t₀, t₁, t₂] with htdef
  have hsum : ∑ i, t i = t₀ + t₁ + t₂ := by simp [htdef, Fin.sum_univ_three]
  have hwsum : ∑ i, windowMass P a (t i) =
      windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ := by
    simp [htdef, Fin.sum_univ_three]
  have ht (i : Fin 3) : 0 ≤ t i := by fin_cases i <;> simp [htdef, h₀, h₁, h₂]
  set T : Fin 3 → ℕ → ℕ := fun i n => ⌊t i * n⌋₊ with hTdef
  have hT (i : Fin 3) : Tendsto (fun n => (T i n : ℝ) / n) U (𝓝 (t i)) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (ht i)))
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hbudget : ∀ᶠ n in U, ∑ i, T i n + 1 ≤ n + leastPositive (S n) := by
    have hlhs : Tendsto (fun n => ((∑ i, T i n + 1 : ℕ) : ℝ) / n) U (𝓝 (∑ i, t i)) := by
      have h := (((hT 0).add (hT 1)).add (hT 2)).add h1n
      rw [add_zero, ← Fin.sum_univ_three (f := t)] at h
      refine h.congr fun n => ?_
      push_cast
      rw [Fin.sum_univ_three]
      ring
    have hrhs : Tendsto (fun n => ((n + leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (1 + a)) := by
      have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
        tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
      exact (hone.add hP.scale).congr fun n => by push_cast; rw [add_div]
    filter_upwards [hlhs.eventually_lt hrhs (by rw [hsum]; exact hbud),
      hl (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_div_iff_of_pos_right hn'] at h
    exact_mod_cast h.le
  obtain ⟨e, -, -, θ, he0, -, hθ, -, ⟨-, hed, -⟩, -, -, -, hlow⟩ :=
    T3.saturatedTriple 30 U S P a _ a (∑ i, windowMass P a (t i) - a) t T hP h30 hx hT
      hbudget
      (fun i j hij => Eventually.of_forall fun n =>
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right hij (Nat.cast_nonneg n)))
      (by ring) (by rw [hwsum]; linarith)
  rw [hsum, hwsum] at hlow
  have he0 : (0 : ℝ) < e * (windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ - a) :=
    mul_pos (by exact_mod_cast (show 0 < e by omega)) (by linarith)
  have hpos : ∀ᶠ n : ℕ in U, 0 < n := hl (eventually_gt_atTop 0)
  obtain ⟨n, hgn, hlown, hθn, hxa, hxc, hn, hnS⟩ :=
    (hgcd.and (hlow.and ((hθ.eventually (gt_mem_nhds (show (0 : ℝ) <
      1 - (t₀ + t₁ + t₂) + 2 * a +
        e * (windowMass P a t₀ + windowMass P a t₁ + windowMass P a t₂ - a) - c by
          linarith))).and
      ((hP.scale.eventually (lt_mem_nhds ha)).and ((hP.scale.eventually (gt_mem_nhds hac)).and
        (hpos.and hx.mem)))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at hθn hxc
  rw [lt_div_iff₀ hn', zero_mul] at hxa
  have hcn : (⌊c * n⌋₊ : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg (ha.le.trans hac.le) hn'.le)
  have hzero (z : ℕ) (hz : z ∈ S n) (hz0 : 0 < z) (hzc : z ≤ ⌊c * n⌋₊) : (z : ZMod e) = 0 := by
    by_contra hne
    have hzn : z ≤ n := hzc.trans (Nat.floor_le_of_le (by nlinarith))
    have h := hlown z hz hzn hne
    have hzc' : (z : ℝ) ≤ ⌊c * n⌋₊ := by exact_mod_cast hzc
    linarith
  have hx0 : 0 < leastPositive (S n) := by exact_mod_cast hxa
  have hxc' : leastPositive (S n) ≤ ⌊c * n⌋₊ := Nat.le_floor hxc.le
  have h1 := hgn e fun z hz hz0 hzc => by
    rw [hzero z hz hz0 hzc, hzero _ hnS hx0 hxc']
  exact hed (by rw [h1]; exact one_dvd 30)

/-- **The unit donor.** On multiples of 30, under the gates of `Row14.heavyDonor`, excess at `s₀`
and a donor mass `p = P(a + W)` above `W/4` are incompatible. -/
theorem unitDonor (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hs₀ : 37 / 84 ≤ s₀) (hs₁ : s₀ ≤ 11 / 24) (hH : 5 * a ≤ 2 - 3 * s₀)
    (hW8 : 13 - 24 * s₀ ≤ 19 * a) (hgap : 7 - 9 * s₀ < 25 * a) (hm : s₀ - 1 / 3 < P s₀)
    (hp : (1 - 7 * a) / 12 < P (a + (1 - 7 * a) / 3)) : False := by
  classical
  have hl := hP.le_atTop
  have ha : 0 < a := by linarith
  have hL := donorShell_lt hP h30 (by linarith) (by linarith) hm
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  obtain ⟨y, b, hbt, hPb, hlo, hhi, hbLim, hyS, hgcd, hblock⟩ :=
    Row14.heavyDonor hP h30 hs₀ hs₁ hH hW8 hgap hm hp
  set W := (1 - 7 * a) / 3 with hW
  set p := P (a + W) with hpdef
  have hres : ∀ᶠ n : ℕ in U, (n : ZMod 1) = 0 :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  have hfill1 {A Z : ℕ → ℝ} (hf : ∀ᶠ n in U, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
      ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod 1) = 0 → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n :=
    hf.mono fun n hn z _ => hn z
  -- The sevenfold block: `5w + 2p ≤ 3W`.
  have h7 : 7 * a + 5 * (b - a) + 2 * p ≤ 1 := by
    obtain ⟨A, Z, hA, hZ, hfill⟩ := hblock 7 (by norm_num)
    rcases one_le_or_le_one_of_block hP hres hA hZ (hfill1 hfill) with h | h <;>
      push_cast at h <;> linarith
  -- The top member `M_n` of the prefix through `s` has scale `m ≤ s - q`.
  obtain ⟨A₄, Z₄, hA₄, hZ₄, hfill₄⟩ := hblock 4 (by norm_num)
  obtain ⟨M, m, -, hms, hPm, hMlim, -, hMmem⟩ :=
    exists_prefixTop hP (s := s₀) (by linarith) (by linarith)
  have hMS : ∀ᶠ n in U, M n ∈ S n := hMmem.mono fun n hn => (mem_prefixMembers.mp hn.2.1).2
  obtain ⟨hMn, hNlim⟩ := tendsto_target_sub hl hMlim (by linarith)
  have hNS : ∀ᶠ n in U, n - M n ∉ S n := by
    filter_upwards [hMS, hMn, hP.omits] with n hM hMn ho hN
    apply ho
    have h := (S n).add_mem hN hM
    rwa [Nat.sub_add_cancel hMn] at h
  have hmK : m ≤ 1 - 4 * a - 2 * (b - a) - 2 * p := by
    by_contra! hgt
    have hmem := mem_of_block hl hA₄ hZ₄ hNlim (by push_cast; linarith) (by push_cast; linarith)
      (hfill1 hfill₄) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    obtain ⟨n, hn, hn'⟩ := (hmem.and hNS).exists
    exact hn' hn
  set q := max 0 (2 * (b - a) + 2 * p - (1 - s₀ - 4 * a)) with hqdef
  have hq0 : 0 ≤ q := le_max_left _ _
  have hqX : 2 * (b - a) + 2 * p - (1 - s₀ - 4 * a) ≤ q := le_max_right _ _
  have hmq : q ≤ s₀ - m := max_le (by linarith) (by linarith)
  -- The translated fivefold block empties `(a + W, a + 3W/2 - w + p)`.
  obtain ⟨A₅, Z₅, hA₅, hZ₅, hfill₅⟩ := hblock 5 (by norm_num)
  have hflat := (exclusion U S P (a + W) (a + 3 * W / 2 - (b - a) + p) hP.toIsProfile hP.omits
    fun z ζ hlo hhi hzS hzlim => by
      have h2z : Tendsto (fun n => ((2 * z n : ℕ) : ℝ) / n) U (𝓝 (2 * ζ)) :=
        (hzlim.const_mul 2).congr fun n => by push_cast; ring
      obtain ⟨hzn, h2lim⟩ := tendsto_target_sub hl h2z (by linarith)
      have hmem := mem_of_block hl hA₅ hZ₅ h2lim (by push_cast; linarith)
        (by push_cast; linarith) (hfill1 hfill₅)
        (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      filter_upwards [hmem, hzn, hzS] with n hn hzn' hz
      have h := (S n).add_mem hn ((S n).add_mem hz hz)
      rwa [← two_mul, Nat.sub_add_cancel hzn'] at h).2
  set u := 1 - s₀ - a with hu
  have hp' := profile_le_of_flat hP.toIsProfile (c := u - 2 * a) (by linarith) hflat
    (by linarith)
  have hX : max 0 (u - 2 * a - (a + 3 * W / 2 - (b - a) + p)) ≤ 3 * W / 7 - p :=
    max_le (by linarith) (by linarith)
  -- Two saturated triples at the period `x_n` bound `P(u)`.
  have hw₁ := windowSum_le_thirty hP h30 ha (c := a + W) (by linarith) (by linarith) hgcd
    (t₀ := u) (t₁ := u) (t₂ := u - 2 * a) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hw₂ := windowSum_le_thirty hP h30 ha (c := a + W) (by linarith) (by linarith) hgcd
    (t₀ := u) (t₁ := u - a) (t₂ := u - a) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  simp only [windowMass] at hw₁ hw₂
  rw [hzero (u - 2 * a - a) (by linarith)] at hw₁
  rw [show u - a - a = u - 2 * a by ring] at hw₂
  have hPu : P u ≤ 3 / 28 := by linarith
  have hmu : u < m := by
    by_contra! h
    have := profile_monotone hP.toIsProfile h
    linarith
  by_cases hcase : b - a ≤ W / 2 - (s₀ - (1 - a) / 2) + q
  · -- The reflections `n - M_n - z` of the donor are vacant sites of the shell.
    have hpair := pairCount_of_omitted hP.toIsProfile hl hNlim hNS ha.le
      (show a ≤ b by linarith) (by linarith)
    rw [hPb, hzero a le_rfl] at hpair
    have h₁ := profile_sub_le hP.toIsProfile (show 1 - m - a ≤ s₀ by linarith)
    have h₂ := profile_sub_le hP.toIsProfile (show (1 + 2 * a) / 3 ≤ 1 - m - b by linarith)
    linarith
  · -- The shell gap of `[t, s - q]` forbids the donor top.
    replace hcase := not_le.mp hcase
    have hT : Tendsto (fun n : ℕ => (⌊(1 + 2 * a) / 3 * n⌋₊ : ℝ) / n) U (𝓝 ((1 + 2 * a) / 3)) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    have hE : Tendsto (fun n : ℕ => (⌊(s₀ - q) * n⌋₊ : ℝ) / n) U (𝓝 (s₀ - q)) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    have hgap := (shellGap U S P a _ _ _ _ hP hT hE (by linarith)).2 y b hyS hbLim
    have hPsq := profile_monotone hP.toIsProfile (show m ≤ s₀ - q by linarith)
    exact hgap ⟨by linarith, by linarith⟩

end Erdos361.Row14
