module

public import Erdos361.UpperBound.Anchors.A15.DonorGeometry
import Erdos361.Reciprocal.RepeatedSumset
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # The shadow lemma

Let the donor `X_n = S_n ∩ [x_n, c n]` have least element
`x_n`, greatest element `y_n`, difference step `d`, size `N_n` and normalized length
`L_n = (y_n - x_n)/d`. Its `h`-fold sums `h X_n = h x_n + d (h B_n)` lie in the class of `h x_n`
modulo `d` in `[h x_n, h y_n]`, and Lev's growth inequality, summed over the arities below `h`,
shows that they miss at most `h L_n - Σ_{i<h} min(L_n, (i + 1)(N_n - 2) + 1)` integers of that
class there. A member `z` of a class `q` with `n ≡ j q + h x_n` and `j z + h x_n ≤ n ≤ j z + h y_n`
gives the integer `n - j z` of that class, which `h X_n` misses since `n ∉ S_n`, and distinct
members give distinct integers. In the limit the members of class `q` in the reflected layer
`[(1 - h(a + w))/j, (1 - h a)/j]` number at most `δ n + o(n)` with
`δ = Σ_{i<h} (w/d - min(w/d, (i + 1) p))`.

`exists_shadowDonor` builds A15's donor geometry from the cutoffs `⌊c n⌋` exactly as
`A15.exists_donorGeometry` does, and adds this miss bound for the same step, residue and span. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T7

open Shared

/-- Lev's growth inequality summed over the arities below `h`:
`|h B| ≥ 1 + Σ_{i<h} min(L, (i + 1)(|B| - 2) + 1)`. -/
theorem card_nsmul_lev {B : Finset ℕ} {L : ℕ} (h0 : 0 ∈ B) (hL : L ∈ B)
    (hB : B ⊆ Finset.Icc 0 L) (hgcd : B.gcd id = 1) (hN : 3 ≤ B.card) :
    ∀ h : ℕ, 1 + ∑ i ∈ Finset.range h, min L ((i + 1) * (B.card - 2) + 1) ≤ (h • B).card
  | 0 => by
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact Finset.card_pos.mpr ⟨0, by simp⟩
  | h + 1 => by
    have ih := card_nsmul_lev h0 hL hB hgcd hN h
    have hg := levGrowth B L h h0 hL hB hgcd hN
    change (h • B).card + _ ≤ ((h + 1) • B).card at hg
    rw [Finset.sum_range_succ]
    omega

/-- **The finite miss count.** Let `X ⊆ S` have least element `x`, greatest element `y`,
difference step `d` and at least three members, and let `n ∉ S`. Members `z ∈ A` of `S` with
`n ≡ j z + h x` modulo `d` and `j z + h x ≤ n ≤ j z + h y`, `j ≥ 1`, number at most
`h L - Σ_{i<h} min(L, (i + 1)(|X| - 2) + 1)` with `L = (y - x)/d`: each gives an integer
`n - j z` of the class of `h x` in `[h x, h y]` that `h X` misses. -/
theorem card_reflected_le {S : AddSubmonoid ℕ} {X A : Finset ℕ} {x y n j h d : ℕ} (hj : 1 ≤ j)
    (hXS : ∀ z ∈ X, z ∈ S) (hx : x ∈ X) (hy : y ∈ X) (hX : X ⊆ Finset.Icc x y)
    (hN : 3 ≤ X.card) (hd : differenceStep X x = d) (hn : n ∉ S)
    (hA : ∀ z ∈ A, z ∈ S ∧ (n : ZMod d) = ((j * z + h * x : ℕ) : ZMod d) ∧ j * z + h * x ≤ n ∧
      n ≤ j * z + h * y) :
    A.card + ∑ i ∈ Finset.range h, min ((y - x) / d) ((i + 1) * (X.card - 2) + 1) ≤
      h * ((y - x) / d) := by
  classical
  have hlt : x < y := by
    have := Finset.card_le_card hX
    rw [Nat.card_Icc] at this
    omega
  obtain ⟨B, hd0, hdL, h0B, hLB, hBsub, hgcd, hcard, hXB⟩ := exists_normalizedBlock hx hy hX hlt
  rw [hd] at hd0 hdL hLB hBsub hXB
  set L := (y - x) / d with hL
  have hhy : h * y = h * x + h * (y - x) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hlt.le]
  have hhL : h * (y - x) = d * (h * L) := by rw [← hdL]; ring
  -- each member gives a missed integer of the `h`-fold block
  let φ (z : ℕ) : ℕ := (n - (j * z + h * x)) / d
  have hφ (z : ℕ) (hz : z ∈ A) : d * φ z = n - (j * z + h * x) := by
    obtain ⟨-, hmod, -, -⟩ := hA z hz
    have hmod' := (ZMod.natCast_eq_natCast_iff' n (j * z + h * x) d).mp hmod
    have hdvd : d ∣ n - (j * z + h * x) :=
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod')
    exact Nat.mul_div_cancel' hdvd
  have hmaps : ∀ z ∈ A, φ z ∈ Finset.range (h * L + 1) \ h • B := by
    intro z hz
    obtain ⟨hzS, -, hle, hge⟩ := hA z hz
    have hdz := hφ z hz
    rw [Finset.mem_sdiff, Finset.mem_range]
    refine ⟨?_, fun hmem => hn ?_⟩
    · have hle' : d * φ z ≤ d * (h * L) := by omega
      have := Nat.le_of_mul_le_mul_left hle' hd0
      omega
    · have hword := mul_add_mem_nsmul_image (lo := x) (d := d) hmem
      rw [← hXB, hdz, show h * x + (n - (j * z + h * x)) = n - j * z by omega] at hword
      have hmemS := mem_of_mem_nsmul hXS hword
      have hjz : j * z ∈ S := by simpa [nsmul_eq_mul] using S.nsmul_mem hzS j
      simpa [Nat.sub_add_cancel (show j * z ≤ n by omega)] using S.add_mem hmemS hjz
  have hinj : Set.InjOn φ A := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h₁ := hφ z₁ hz₁
    have h₂ := hφ z₂ hz₂
    have hle₁ := (hA z₁ hz₁).2.2.1
    have hle₂ := (hA z₂ hz₂).2.2.1
    have hφeq : d * φ z₁ = d * φ z₂ := by rw [heq]
    have : j * z₁ = j * z₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hA' := Finset.card_le_card_of_injOn φ hmaps hinj
  have hsub : h • B ⊆ Finset.range (h * L + 1) := by
    intro t ht
    have := Reciprocal.repeatedSumset_subset_Icc hBsub h ht
    rw [Finset.mem_Icc] at this
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range] at hA'
  have hgrow := card_nsmul_lev h0B hLB hBsub hgcd (hcard ▸ hN) h
  rw [hcard] at hgrow
  have hcardle : (h • B).card ≤ h * L + 1 := by
    simpa using Finset.card_le_card hsub
  omega

/-- A natural number at least `1` and at most `⌊v⌋₊` is at most `v`. -/
theorem le_of_le_floor {z : ℕ} {v : ℝ} (hz1 : 1 ≤ z) (hz : z ≤ ⌊v⌋₊) : (z : ℝ) ≤ v := by
  have hv : 0 ≤ v := by
    by_contra! hv
    rw [Nat.floor_of_nonpos hv.le] at hz
    omega
  exact (Nat.cast_le.mpr hz).trans (Nat.floor_le hv)

/-- **The shadow donor**. A positive donor below a cutoff `c ≥ 0` has A15's donor geometry
with step `d`, residue `ρ` and span `w`, and for `j ≥ 1` and a class `q` with `n ≡ j q + h ρ`
modulo `d`, the members of class `q` in the reflected layer `[(1 - h(a + w))/j, (1 - h a)/j]`,
narrowed by any `ε > 0`, number at most `(δ + ε) n` with
`δ = Σ_{i<h} (w/d - min(w/d, (i + 1) P(c)))`. -/
theorem exists_shadowDonor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hc : 0 ≤ c) (hp : 0 < P c)
    (hpos : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    ∃ D : A15.DonorGeometry U S a c (P c),
      ∀ (j h : ℕ) (q : ZMod D.step), 1 ≤ j →
        (∀ᶠ n : ℕ in U, (n : ZMod D.step) = j * q + h * D.residue) →
        ∀ l u : ℝ, 1 - h * (a + D.span) ≤ j * l → j * u ≤ 1 - h * a → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n : ℕ in U, ((labelMembers (S n) ⌊(u - ε) * n⌋₊ D.step q).card : ℝ) -
              (labelMembers (S n) ⌊(l + ε) * n⌋₊ D.step q).card ≤
            (∑ i ∈ Finset.range h, (D.span / D.step - min (D.span / D.step) ((i + 1) * P c)) +
              ε) * n := by
  classical
  let T (n : ℕ) := ⌊c * n⌋₊
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 c) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hc))
  -- The construction of `A15.exists_donorGeometry` at the cutoffs `T`.
  let x (n : ℕ) := leastPositive (S n)
  let X (n : ℕ) := (Finset.Icc 1 (T n)).filter (· ∈ S n)
  let y (n : ℕ) := if h : (X n).Nonempty then (X n).max' h else 0
  have hmass : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c)) :=
    profileAlongCutoffs U S P hP.toIsProfile T c hT
  have hnonempty : ∀ᶠ n : ℕ in U, (X n).Nonempty := by
    filter_upwards [hmass.eventually (lt_mem_nhds hp)] with n hn
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero (fun h => by
      rw [h, Nat.cast_zero, zero_div] at hn; exact lt_irrefl _ hn))
  have hX : ∀ᶠ n : ℕ in U, x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) := by
    filter_upwards [hnonempty, hpos] with n hn hxn
    have hy : y n ∈ X n := by simpa [y, hn] using (X n).max'_mem hn
    have hbound : ∀ z ∈ X n, x n ≤ z := by
      intro z hz
      obtain ⟨hz₁, hzS⟩ := Finset.mem_filter.mp hz
      exact Nat.sInf_le ⟨(Finset.mem_Icc.mp hz₁).1, hzS⟩
    have hx : x n ∈ S n := (Nat.sInf_mem (by
      obtain ⟨z, hz⟩ := hn
      exact ⟨z, (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩ :
      {z | 0 < z ∧ z ∈ S n}.Nonempty)).2
    have htop := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxn, (hbound _ hy).trans htop⟩, hx⟩,
      hy, fun z hz => Finset.mem_Icc.mpr ⟨hbound z hz, by simpa [y, hn] using (X n).le_max' z hz⟩⟩
  have hyT : ∀ᶠ n : ℕ in U, y n ≤ T n :=
    hX.mono fun _ hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn.2.1).1).2
  obtain ⟨b, -, -, hb⟩ := boundedTendsto U (fun n => (y n : ℝ) / n) 0 (c + 1) (by
    filter_upwards [hyT, hT.eventually (gt_mem_nhds (lt_add_one c))] with n hn ht
    exact ⟨by positivity,
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)).trans ht.le⟩)
  have hbt' : b ≤ c :=
    le_of_tendsto_of_tendsto hb hT (hyT.mono fun _ hn =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _))
  have hspan : Tendsto (fun n => ((y n - x n : ℕ) : ℝ) / n) U (𝓝 (b - a)) := by
    refine (hb.sub hP.scale).congr' ?_
    filter_upwards [hX] with n hn
    have hn' := (Finset.mem_Icc.mp (hn.2.2 hn.1)).2
    rw [Nat.cast_sub hn', sub_div]
  obtain ⟨d, k, r, hd, hk, -, -, hconst, hlo, hhi, hblock, hlim⟩ :=
    levLimitingBlock U X x y (P c) a (b - a) hP.le_atTop hX hmass hp hP.scale hspan
  have hdiv {n z : ℕ} (h₁ : x n ≤ z) (hz : z ∈ X n) (hd : differenceStep (X n) (x n) = d) :
      (z : ZMod d) = x n := by
    have hdv : d ∣ z - x n := by
      rw [← hd, differenceStep]
      exact Finset.gcd_dvd hz
    have hzero := (ZMod.natCast_eq_zero_iff (z - x n) d).mpr hdv
    rwa [Nat.cast_sub h₁, sub_eq_zero] at hzero
  have hfill (h : ℕ) (hh : 2 * k ≤ h) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = (h : ZMod d) * r →
        ((h : ℝ) * a + 2 * k * (b - a) - (k : ℝ) * (k + 1) * d * P c + ε) * n ≤ z →
        (z : ℝ) ≤ ((h : ℝ) * a + ((h : ℝ) - 2 * k) * (b - a) +
          (k : ℝ) * (k + 1) * d * P c - ε) * n → z ∈ S n := by
    let L := (h : ℝ) * a + 2 * k * (b - a) - (k : ℝ) * (k + 1) * d * P c
    let R := (h : ℝ) * a + ((h : ℝ) - 2 * k) * (b - a) + (k : ℝ) * (k + 1) * d * P c
    have hLt : L < L + ε := lt_add_of_pos_right _ hε
    have hRt : R - ε < R := sub_lt_self _ hε
    filter_upwards [(hlim h).1.eventually (gt_mem_nhds hLt),
      (hlim h).2.eventually (lt_mem_nhds hRt), hblock h hh,
      hP.le_atTop (eventually_gt_atTop 0)] with n hnL hnR hbn hn₀
    intro z hz hz₁ hz₂
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hL := (div_lt_iff₀ hn').mp hnL
    rw [← sub_div] at hnR
    have hR := (lt_div_iff₀ hn').mp hnR
    have hlo : h * x n + d * levEndpoint ((y n - x n) / d) (X n).card ≤ z := by
      have hyp : (↑(h * x n + d * levEndpoint ((y n - x n) / d) (X n).card) : ℝ) < z :=
        hL.trans_le hz₁
      exact_mod_cast hyp.le
    have hhi : z + d * levEndpoint ((y n - x n) / d) (X n).card ≤ h * y n := by
      have hyp := hz₂.trans_lt hR
      have h' : (↑(z + d * levEndpoint ((y n - x n) / d) (X n).card) : ℝ) < h * y n := by
        push_cast at hyp ⊢
        linarith only [hyp]
      exact_mod_cast h'.le
    exact mem_of_mem_nsmul (fun z hz => (Finset.mem_filter.mp hz).2) (hbn z hz hlo hhi)
  let hns : ∀ h i j : ℕ, 2 * k ≤ h →
      (∀ᶠ n : ℕ in U, (n : ZMod d) = ((h + i + j : ℕ) : ZMod d) * r) →
      (1 ≤ (h + i + j : ℝ) * a + (2 * k + j) * (b - a) - (k : ℝ) * (k + 1) * d * P c) ∨
      ((h + i + j : ℝ) * a + ((h : ℝ) - 2 * k + j) * (b - a) + (k : ℝ) * (k + 1) * d * P c ≤
        1) := by
    intro h i j hh hcongr
    by_contra! hbad
    let W (n : ℕ) := i * x n + j * y n
    let dens (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
    have hW : Tendsto (fun n => (W n : ℝ) / n) U (𝓝 ((i : ℝ) * a + j * b)) := by
      simpa only [W, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc] using
        (hP.scale.const_mul (i : ℝ)).add (hb.const_mul (j : ℝ))
    have hL := (hlim h).1.add hW
    have hR := (hlim h).2.add hW
    have hbelow : (h : ℝ) * a + 2 * k * (b - a) - (k : ℝ) * (k + 1) * d * P c + (i * a + j * b) <
        1 := by
      nlinarith only [hbad.1]
    have habove : 1 < (h : ℝ) * a + ((h : ℝ) - 2 * k) * (b - a) + (k : ℝ) * (k + 1) * d * P c +
        (i * a + j * b) := by nlinarith only [hbad.2]
    have hfalse : ∀ᶠ n : ℕ in U, False := by
      filter_upwards [hL.eventually (gt_mem_nhds hbelow), hR.eventually (lt_mem_nhds habove), hX,
        hconst, hblock h hh, hcongr, hP.omits, hP.le_atTop (eventually_gt_atTop 0)]
        with n hLn hRn hXn hcn hBn hres hnot hn₀
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hleft : h * x n + dens n + W n ≤ n := by
        rw [← add_div, div_lt_iff₀ hn', one_mul] at hLn
        exact_mod_cast (le_of_lt hLn)
      have hright : (n - W n) + dens n ≤ h * y n := by
        have hR' : 1 < ((h * y n : ℕ) + W n - (dens n : ℝ)) / n := by
          rw [sub_div, add_div]
          linarith only [hRn]
        have hi := (lt_div_iff₀ hn').mp hR'
        rw [one_mul] at hi
        have hw : W n ≤ n := by omega
        have hu : (n : ℝ) - W n + dens n ≤ (h * y n : ℕ) := by linarith
        rw [← Nat.cast_sub hw] at hu
        exact_mod_cast hu
      have hWmod : (W n : ZMod d) = ((i + j : ℕ) : ZMod d) * r := by
        have hymod := hdiv (Finset.mem_Icc.mp (hXn.2.2 hXn.1)).2 hXn.2.1 hcn.1
        dsimp [W]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hymod, hcn.2.2, Nat.cast_add, add_mul]
      have hremres : ((n - W n : ℕ) : ZMod d) = (h : ZMod d) * r := by
        rw [Nat.cast_sub (by omega), hres, hWmod]
        push_cast
        ring
      have hremLo : h * x n + dens n ≤ n - W n := by omega
      have hrem := hBn (n - W n) hremres hremLo hright
      have hnS := mem_of_mem_nsmul (fun z hz => (Finset.mem_filter.mp hz).2) hrem
      have hxS := (Finset.mem_filter.mp hXn.1).2
      have hyS := (Finset.mem_filter.mp hXn.2.1).2
      have hWS : W n ∈ S n := by
        dsimp [W]
        exact (S n).add_mem (by simpa [nsmul_eq_mul] using (S n).nsmul_mem hxS i)
          (by simpa [nsmul_eq_mul] using (S n).nsmul_mem hyS j)
      exact hnot (by
        simpa [Nat.sub_add_cancel (show W n ≤ n by omega)] using (S n).add_mem hnS hWS)
    exact hfalse.exists.choose_spec
  refine ⟨⟨d, k, b - a, r, ⟨hd, hk⟩, ⟨hlo, hhi, by linarith⟩,
    hconst.mono (fun _ hn => hn.2.2), hfill, hns⟩, ?_⟩
  -- The miss bound.
  dsimp only
  intro j h q hj hres l u hl hu ε hε
  have hn0 : ∀ᶠ n : ℕ in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hℓ : Tendsto (fun n => ((y n - x n : ℕ) : ℝ) / n / d) U (𝓝 ((b - a) / d)) :=
    hspan.div_const _
  have hdef : Tendsto (fun n => ∑ i ∈ Finset.range h,
      (((y n - x n : ℕ) : ℝ) / n / d - min (((y n - x n : ℕ) : ℝ) / n / d)
        ((i + 1) * (((X n).card : ℝ) / n) - (2 * (i + 1) - 1) / n))) U
      (𝓝 (∑ i ∈ Finset.range h, ((b - a) / d - min ((b - a) / d) ((i + 1) * P c)))) := by
    refine tendsto_finsetSum _ fun i _ => hℓ.sub (hℓ.min ?_)
    have h0 : Tendsto (fun n : ℕ => (2 * ((i : ℝ) + 1) - 1) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).mono_left hP.le_atTop
    simpa using (hmass.const_mul ((i : ℝ) + 1)).sub h0
  set ε' := ε / (h + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hhε : (h : ℝ) * ε' ≤ ε := by
    rw [hε', ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hdef.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    hP.scale.eventually (gt_mem_nhds (lt_add_of_pos_right a hε'0)),
    hb.eventually (lt_mem_nhds (sub_lt_self b hε'0)),
    hmass.eventually (lt_mem_nhds (half_lt_self hp)),
    hP.le_atTop (eventually_gt_atTop ⌈6 / P c⌉₊), hX, hconst, hres, hP.omits, hn0]
    with n hdefn hxn hyn hNn hnbig hXn hcn hresn hnot hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hxn' : (x n : ℝ) ≤ (a + ε') * n := ((div_lt_iff₀ hn').mp hxn).le
  have hyn' : (b - ε') * n ≤ y n := ((lt_div_iff₀ hn').mp hyn).le
  -- the donor has at least three members
  have hN : 3 ≤ (X n).card := by
    have h6 : 6 / P c < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnbig)
    have h6' : 6 < P c * n := by rwa [div_lt_iff₀ hp, mul_comm] at h6
    have hN' : P c / 2 * n < (X n).card := (lt_div_iff₀ hn').mp hNn
    have : (3 : ℝ) < (X n).card := by nlinarith
    exact_mod_cast this.le
  -- the members of class `q` between the narrowed ends are reflected members
  set A := labelMembers (S n) ⌊(u - ε) * n⌋₊ d q \ labelMembers (S n) ⌊(l + ε) * n⌋₊ d q
  have hmiss := card_reflected_le (S := S n) (X := X n) (A := A) (x := x n) (y := y n) (n := n)
    (j := j) (h := h) (d := d) hj (fun z hz => (Finset.mem_filter.mp hz).2) hXn.1 hXn.2.1
    hXn.2.2 hN hcn.1 hnot (by
      intro z hz
      obtain ⟨hzu, hzl⟩ := Finset.mem_sdiff.mp hz
      rw [mem_labelMembers] at hzu hzl
      obtain ⟨hz1, hzle, hzS, hzq⟩ := hzu
      have hzl' : ⌊(l + ε) * n⌋₊ < z := by
        by_contra! hle
        exact hzl ⟨hz1, hle, hzS, hzq⟩
      have hzu' : (z : ℝ) ≤ (u - ε) * n := le_of_le_floor hz1 hzle
      have hzl'' : (l + ε) * n < z := Nat.lt_of_floor_lt hzl'
      refine ⟨hzS, ?_, ?_, ?_⟩
      · rw [hresn]
        push_cast
        rw [hzq, hcn.2.2]
      · have h₁ := mul_le_mul_of_nonneg_left hzu' (Nat.cast_nonneg (α := ℝ) j)
        have h₂ := mul_le_mul_of_nonneg_left hxn' (Nat.cast_nonneg (α := ℝ) h)
        have h₃ := mul_le_mul_of_nonneg_right hu hn'.le
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have : (j * z + h * x n : ℝ) ≤ n := by
          linarith [mul_le_mul_of_nonneg_right hhε hn'.le,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hj') hε.le) hn'.le]
        exact_mod_cast this
      · have h₁ := mul_le_mul_of_nonneg_left hzl''.le (Nat.cast_nonneg (α := ℝ) j)
        have h₂ := mul_le_mul_of_nonneg_left hyn' (Nat.cast_nonneg (α := ℝ) h)
        have h₃ := mul_le_mul_of_nonneg_right hl hn'.le
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have : (n : ℝ) ≤ j * z + h * y n := by
          linarith [mul_le_mul_of_nonneg_right hhε hn'.le,
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hj') hε.le) hn'.le]
        exact_mod_cast this)
  -- the miss count in the limit
  have hxy : x n ≤ y n := (Finset.mem_Icc.mp (hXn.2.2 hXn.1)).2
  have hdL : d * ((y n - x n) / d) = y n - x n := by
    rw [← hcn.1]
    exact Nat.mul_div_cancel' (by rw [differenceStep]; exact Finset.gcd_dvd hXn.2.1)
  have hninv : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn'.ne'
  have hdinv : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast (by omega : d ≠ 0))
  have hLreal : (((y n - x n) / d : ℕ) : ℝ) = ((y n - x n : ℕ) : ℝ) / n / d * n := by
    have : ((y n - x n : ℕ) : ℝ) = d * (((y n - x n) / d : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, hdL]
    rw [this]
    linear_combination (-(((y n - x n) / d : ℕ) : ℝ) * n * (n : ℝ)⁻¹) * hdinv -
      (((y n - x n) / d : ℕ) : ℝ) * hninv
  have hcount : (A.card : ℝ) ≤ n * ∑ i ∈ Finset.range h,
      (((y n - x n : ℕ) : ℝ) / n / d - min (((y n - x n : ℕ) : ℝ) / n / d)
        ((i + 1) * (((X n).card : ℝ) / n) - (2 * (i + 1) - 1) / n)) := by
    have hmiss' : (A.card : ℝ) + ∑ i ∈ Finset.range h,
        min (((y n - x n) / d : ℕ) : ℝ) ((i + 1) * (((X n).card : ℝ) - 2) + 1) ≤
          h * (((y n - x n) / d : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hmiss
      push_cast [Nat.cast_sub (show 2 ≤ (X n).card by omega)] at this
      exact this
    rw [Finset.mul_sum]
    have hterm (i : ℕ) : (n : ℝ) * (((y n - x n : ℕ) : ℝ) / n / d -
        min (((y n - x n : ℕ) : ℝ) / n / d)
          ((i + 1) * (((X n).card : ℝ) / n) - (2 * (i + 1) - 1) / n)) =
        (((y n - x n) / d : ℕ) : ℝ) -
          min (((y n - x n) / d : ℕ) : ℝ) ((i + 1) * (((X n).card : ℝ) - 2) + 1) := by
      have e₁ : (n : ℝ) * (((y n - x n : ℕ) : ℝ) / n / d) = ((y n - x n : ℕ) : ℝ) / n / d * n :=
        mul_comm _ _
      have e₂ : (n : ℝ) * ((i + 1) * (((X n).card : ℝ) / n) - (2 * (i + 1) - 1) / n) =
          (i + 1) * (((X n).card : ℝ) - 2) + 1 := by
        linear_combination (((i : ℝ) + 1) * (X n).card - (2 * (i + 1) - 1)) * hninv
      rw [mul_sub, mul_min_of_nonneg _ _ hn'.le, e₁, e₂, hLreal]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  have hsdiff := Finset.card_le_card_sdiff_add_card
    (s := labelMembers (S n) ⌊(u - ε) * n⌋₊ d q) (t := labelMembers (S n) ⌊(l + ε) * n⌋₊ d q)
  have hsdiff' : ((labelMembers (S n) ⌊(u - ε) * n⌋₊ d q).card : ℝ) ≤
      A.card + (labelMembers (S n) ⌊(l + ε) * n⌋₊ d q).card := by exact_mod_cast hsdiff
  have := mul_lt_mul_of_pos_left hdefn hn'
  linarith

end Erdos361.T7
