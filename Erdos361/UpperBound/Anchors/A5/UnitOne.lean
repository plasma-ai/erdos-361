module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A5.Terminal
import Erdos361.UpperBound.Anchors.A5.Types
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.ShortDonorCaps
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.DonorShell
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Anchor A5 at the terminal scales: the unit donor

On `17/133 ≤ a ≤ 19/140`, a donor of Lev type `(1,1)` with span `w` and mass `p > W/4` cannot
coexist with excess at `s = 37/84`. Avoiding the target forces `5w + 2p ≤ 3W` on the sevenfold
block. The reflected fourfold block bounds the top member `m` of the prefix through `s` by
`s - q`, `q = (2w + 2p - K)₊`, `K = 1 - s - 4a`. The translated fivefold block empties the
donor's right neighbourhood, so `P(a + K) ≤ 3W/7`, and two saturated triples at the period
`x_n`, whose labels would put the donor in one class, give `P(u) ≤ 3/28` at `u = 1 - s - a`;
hence `m > u`. If `w ≤ H + q` the reflections `n - M_n - z` of the donor fill the shell with
vacancies; otherwise the shell gap of `[t, s - q]` forbids the donor top. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A5

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Pair count at omitted targets.** If `N n ∉ S n` with `N n / n → ν`, then for
`0 ≤ α ≤ β < ν`, `(P β - P α) + (P (ν - α) - P (ν - β)) ≤ β - α`. -/
theorem pairCount_of_omitted (hP : IsProfile U S P) (hl : (U : Filter ℕ) ≤ atTop) {N : ℕ → ℕ}
    {ν α β : ℝ} (hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 ν)) (hNS : ∀ᶠ n in U, N n ∉ S n)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβν : β < ν) :
    (P β - P α) + (P (ν - α) - P (ν - β)) ≤ β - α := by
  have hfloor (γ : ℝ) (hγ : 0 ≤ γ) : Tendsto (fun n : ℕ => (⌊γ * n⌋₊ : ℝ) / n) U (𝓝 γ) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hγ))
  have h1n := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl
  have hlt (γ : ℝ) (hγ : 0 ≤ γ) (hγν : γ < ν) : ∀ᶠ n : ℕ in U, ⌊γ * n⌋₊ < N n := by
    filter_upwards [(hN.sub (hfloor γ hγ)).eventually (lt_mem_nhds (sub_pos.mpr hγν)),
      hl (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← sub_div] at h
    exact_mod_cast sub_pos.mp ((div_pos_iff_of_pos_right hn').mp h)
  have hcut (γ : ℝ) (hγ : 0 ≤ γ) (hγν : γ < ν) :
      Tendsto (fun n : ℕ => (semigroupPrefixCard (S n) (N n - ⌊γ * n⌋₊ - 1) : ℝ) / n) U
        (𝓝 (P (ν - γ))) := by
    refine profileAlongCutoffs U S P hP _ (ν - γ) ?_
    have h := (hN.sub (hfloor γ hγ)).sub h1n
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hlt γ hγ hγν] with n hn
    rw [Nat.cast_sub (by omega), Nat.cast_sub hn.le]
    push_cast
    ring
  have hβ0 : 0 ≤ β := hα.trans hαβ
  have hlim := ((hP.tendsto β).add (hcut α hα (hαβ.trans_lt hβν))).sub
    ((hP.tendsto α).add (hcut β hβ0 hβν))
  have hright : Tendsto (fun n : ℕ => β - α + 1 / (n : ℝ)) U (𝓝 (β - α)) := by
    simpa using tendsto_const_nhds.add h1n
  have hbound := le_of_tendsto_of_tendsto hlim hright (by
    filter_upwards [hNS, hl (eventually_gt_atTop 0), hlt β hβ0 hβν] with n hn hpos hβN
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hab : ⌊α * n⌋₊ ≤ ⌊β * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hαβ hn'.le)
    have hfin : ((semigroupPrefixCard (S n) ⌊β * n⌋₊ +
        semigroupPrefixCard (S n) (N n - ⌊α * n⌋₊ - 1) + ⌊α * n⌋₊ : ℕ) : ℝ) ≤
        ((⌊β * n⌋₊ + semigroupPrefixCard (S n) ⌊α * n⌋₊ +
          semigroupPrefixCard (S n) (N n - ⌊β * n⌋₊ - 1) : ℕ) : ℝ) := by
      exact_mod_cast pairCount_prefix hn hab hβN.le
    push_cast at hfin
    have hbβ : (⌊β * n⌋₊ : ℝ) ≤ β * n := Nat.floor_le (mul_nonneg hβ0 hn'.le)
    have hαa := Nat.lt_floor_add_one (α * n)
    change (semigroupPrefixCard (S n) ⌊β * n⌋₊ : ℝ) / n +
        (semigroupPrefixCard (S n) (N n - ⌊α * n⌋₊ - 1) : ℝ) / n -
        ((semigroupPrefixCard (S n) ⌊α * n⌋₊ : ℝ) / n +
          (semigroupPrefixCard (S n) (N n - ⌊β * n⌋₊ - 1) : ℝ) / n) ≤ β - α + 1 / n
    rw [← add_div, ← add_div, ← sub_div, show β - α + 1 / (n : ℝ) = (β * n - α * n + 1) / n by
      field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le)
  linarith

/-- The target less a sequence of scale `ζ < 1` has scale `1 - ζ`. -/
theorem tendsto_target_sub (hl : (U : Filter ℕ) ≤ atTop) {z : ℕ → ℕ} {ζ : ℝ}
    (hz : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ)) (hζ : ζ < 1) :
    (∀ᶠ n in U, z n ≤ n) ∧ Tendsto (fun n => ((n - z n : ℕ) : ℝ) / n) U (𝓝 (1 - ζ)) := by
  have hle : ∀ᶠ n in U, z n ≤ n := by
    filter_upwards [hz.eventually (gt_mem_nhds hζ), hl (eventually_gt_atTop 0)] with n h hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_one hn'] at h
    exact_mod_cast h.le
  refine ⟨hle, (tendsto_const_nhds.sub hz).congr' ?_⟩
  filter_upwards [hle, hl (eventually_gt_atTop 0)] with n h hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_sub h, sub_div, div_self hn'.ne']

/-- A profile constant on `(lo, hi)` grows only past `hi`: `P(c) ≤ P(lo) + (c - hi)₊` for
`c ≥ lo`. -/
theorem profile_le_of_flat (hP : IsProfile U S P) {lo hi c : ℝ} (hlh : lo < hi)
    (hflat : ∀ z w : ℝ, lo < z → z < hi → lo < w → w < hi → P z = P w) (hc : lo ≤ c) :
    P c ≤ P lo + max 0 (c - hi) := by
  have hc'c : min c hi ≤ c := min_le_left _ _
  have hc'hi : min c hi ≤ hi := min_le_right _ _
  have hlc' : lo ≤ min c hi := le_min hc hlh.le
  have h₁ : P c ≤ P (min c hi) + max 0 (c - hi) := by
    have h := profile_sub_le hP hc'c
    have hmx : c - min c hi = max 0 (c - hi) := by
      rcases le_total c hi with hch | hch
      · rw [min_eq_left hch, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right hch, max_eq_right (by linarith)]
    linarith
  have h₂ : P (min c hi) ≤ P lo := by
    rcases hlc'.eq_or_lt with h | h
    · exact (congrArg P h).symm.le
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hδ0 : 0 < min (ε / 3) ((min c hi - lo) / 2) := lt_min (by linarith) (by linarith)
    have hδ1 : min (ε / 3) ((min c hi - lo) / 2) ≤ ε / 3 := min_le_left _ _
    have hδ2 : min (ε / 3) ((min c hi - lo) / 2) ≤ (min c hi - lo) / 2 := min_le_right _ _
    set δ := min (ε / 3) ((min c hi - lo) / 2)
    have heq := hflat (min c hi - δ) (lo + δ) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have hm₁ := profile_sub_le hP (show min c hi - δ ≤ min c hi by linarith)
    have hm₂ := profile_sub_le hP (show lo ≤ lo + δ by linarith)
    linarith
  linarith

/-- **A saturated triple at the least member.** If no modulus above `1` puts the prefix through
`c n` in the class of `x_n`, three cutoffs with `∑ t < 1 + a` and `c < 1 - ∑ t + 2a` have window
masses of width `a` at most `a` in all: otherwise every member below
`(1 - ∑ t + 2a + e δ) n - o(n)` would be zero modulo the index `e ≥ 8`. -/
theorem windowSum_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {c : ℝ} (hac : a < c) (hc1 : c ≤ 1)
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
  obtain ⟨e, -, -, θ, -, -, hθ, -, ⟨-, he8⟩, -, -, -, hlow⟩ :=
    saturatedTriple U S P a _ a (∑ i, windowMass P a (t i) - a) t T hP h420 hx hT hbudget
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
  omega

/-- **The unit donor.** On `17/133 ≤ a ≤ 19/140`, excess at `37/84` and a donor mass
`p = P(a + W)` above `W/4` are incompatible. -/
theorem unitOne (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : 17 / 133 ≤ a) (ha₂ : a ≤ 19 / 140) (hm : 3 / 28 < P (37 / 84))
    (hp : (1 - 7 * a) / 12 < P (a + (1 - 7 * a) / 3)) : False := by
  classical
  have hl := hP.le_atTop
  have ha : 0 < a := by linarith
  have hL := shell_lt hP h420 (by linarith) (by linarith) hm
  have hzero (z : ℝ) (hz : z ≤ a) : P z = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale z hz
  obtain ⟨y, b, hbt, hPb, hlo, hhi, hbLim, hyS, hgcd, hblock⟩ :=
    heavyDonor hP h420 ha₁ ha₂ hm hp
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
    exists_prefixTop hP (s := 37 / 84) (by norm_num) (by linarith)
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
  set q := max 0 (2 * (b - a) + 2 * p - (1 - 37 / 84 - 4 * a)) with hqdef
  have hq0 : 0 ≤ q := le_max_left _ _
  have hqX : 2 * (b - a) + 2 * p - (1 - 37 / 84 - 4 * a) ≤ q := le_max_right _ _
  have hmq : q ≤ 37 / 84 - m := max_le (by linarith) (by linarith)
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
  set u := 1 - 37 / 84 - a with hu
  have hp' := profile_le_of_flat hP.toIsProfile (c := u - 2 * a) (by linarith) hflat
    (by linarith)
  have hX : max 0 (u - 2 * a - (a + 3 * W / 2 - (b - a) + p)) ≤ 3 * W / 7 - p :=
    max_le (by linarith) (by linarith)
  -- Two saturated triples at the period `x_n` bound `P(u)`.
  have hw₁ := windowSum_le hP h420 ha (c := a + W) (by linarith) (by linarith) hgcd
    (t₀ := u) (t₁ := u) (t₂ := u - 2 * a) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hw₂ := windowSum_le hP h420 ha (c := a + W) (by linarith) (by linarith) hgcd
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
  by_cases hcase : b - a ≤ W / 2 - (37 / 84 - (1 - a) / 2) + q
  · -- The reflections `n - M_n - z` of the donor are vacant sites of the shell.
    have hpair := pairCount_of_omitted hP.toIsProfile hl hNlim hNS ha.le
      (show a ≤ b by linarith) (by linarith)
    rw [hPb, hzero a le_rfl] at hpair
    have h₁ := profile_sub_le hP.toIsProfile (show 1 - m - a ≤ 37 / 84 by linarith)
    have h₂ := profile_sub_le hP.toIsProfile (show (1 + 2 * a) / 3 ≤ 1 - m - b by linarith)
    linarith
  · -- The shell gap of `[t, s - q]` forbids the donor top.
    replace hcase := not_le.mp hcase
    have hT : Tendsto (fun n : ℕ => (⌊(1 + 2 * a) / 3 * n⌋₊ : ℝ) / n) U (𝓝 ((1 + 2 * a) / 3)) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    have hE : Tendsto (fun n : ℕ => (⌊(37 / 84 - q) * n⌋₊ : ℝ) / n) U (𝓝 (37 / 84 - q)) :=
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))
    have hgap := (shellGap U S P a _ _ _ _ hP hT hE (by linarith)).2 y b hyS hbLim
    have hPsq := profile_monotone hP.toIsProfile (show m ≤ 37 / 84 - q by linarith)
    exact hgap ⟨by linarith, by linarith⟩

end Erdos361.A5
