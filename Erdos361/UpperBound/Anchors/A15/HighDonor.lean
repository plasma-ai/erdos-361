module

public import Erdos361.UpperBound.Anchors.A15.HighAssembly

import Erdos361.Certificates.T6HighDonor.Cover
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reflected receivers at the two high donor seams

At the seams `(d, h) = (1, 16)` and `(3, 15)` of the third high strip, the filled
donor intervals of arities `2, …, 24` reflect into receiver holes. A receiver
hole is an interval free of members of one residue modulo the donor step, up to
`o(n)` at its ends. Holes merge, shrink and translate down by the least element,
and a strip whose other residues lie in holes has at most the density of its
counted residues. With the doubled gates and Kneser growth of the diverging
quotient order, the checked box trees of `Erdos361.Certificates.T6HighDonor` bound
the anchor mass by `B` at both seams. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A15

open Shared Row20
open Erdos361.Certificates

/-- No member of residue `v` modulo `d` lies in `[c, c']`, up to `o(n)` at each end. -/
def ReceiverHole (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (d v : ℕ) (c c' : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in U, ∀ z : ℕ, z ∈ S n → (z : ZMod d) = v →
    (c + ε) * n ≤ z → (z : ℝ) ≤ (c' - ε) * n → False

section Hole

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d v : ℕ}

/-- A hole contains its subintervals. -/
theorem ReceiverHole.shrink {c c' e e' : ℝ} (hc : c ≤ e) (hc' : e' ≤ c')
    (h : ReceiverHole U S d v c c') : ReceiverHole U S d v e e' := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z hz hzv hlo hhi
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact hn z hz hzv ((mul_le_mul_of_nonneg_right (by linarith only [hc]) hn₀).trans hlo)
    (hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [hc']) hn₀))

/-- Strictly overlapping holes merge. -/
theorem ReceiverHole.union {c m m' c' : ℝ} (hlt : m' < m) (h₁ : ReceiverHole U S d v c m)
    (h₂ : ReceiverHole U S d v m' c') : ReceiverHole U S d v c c' := by
  intro ε hε
  let δ := min ε ((m - m') / 2)
  have hδ : 0 < δ := lt_min hε (by linarith only [hlt])
  have hδε : δ ≤ ε := min_le_left _ _
  have hδm : δ ≤ (m - m') / 2 := min_le_right _ _
  filter_upwards [h₁ δ hδ, h₂ δ hδ] with n hn₁ hn₂ z hz hzv hlo hhi
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases hmid : (z : ℝ) ≤ (m - δ) * n
  · exact hn₁ z hz hzv ((mul_le_mul_of_nonneg_right (by linarith only [hδε]) hn₀).trans hlo) hmid
  · refine hn₂ z hz hzv ?_ (hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [hδε]) hn₀))
    have := mul_le_mul_of_nonneg_right (by linarith only [hδm] : m' + δ ≤ m - δ) hn₀
    linarith only [this, hmid]

/-- A member below a hole moves into it by copies of the least element. -/
theorem ReceiverHole.translate {a : ℝ} {g j : ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hx : IsActualPeriod U S (fun n => leastPositive (S n)) a)
    (hres : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod d) = g) {c c' : ℝ}
    (h : ReceiverHole U S d ((v + j * g) % d) (c + j * a) (c' + j * a)) :
    ReceiverHole U S d v c c' := by
  intro ε hε
  set δ := ε / (2 * (j + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hjδ : (j : ℝ) * δ ≤ ε / 2 := by
    rw [hδdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε]
  have hclose : ∀ᶠ n : ℕ in U, |(leastPositive (S n) : ℝ) / n - a| < δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hx.tendsto) δ hδ
  filter_upwards [h (ε / 2) (half_pos hε), hclose, hx.mem, hres, hU (eventually_gt_atTop 0)]
    with n hn hcl hmem hr hn₀ z hz hzv hlo hhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hxlo : (a - δ) * n ≤ leastPositive (S n) :=
    ((lt_div_iff₀ hn').mp (by linarith only [(abs_sub_lt_iff.mp hcl).2])).le
  have hxhi : (leastPositive (S n) : ℝ) ≤ (a + δ) * n :=
    ((div_lt_iff₀ hn').mp (by linarith only [(abs_sub_lt_iff.mp hcl).1])).le
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h₁ := mul_le_mul_of_nonneg_left hxlo hj
  have h₂ := mul_le_mul_of_nonneg_left hxhi hj
  have h₃ := mul_le_mul_of_nonneg_right hjδ hn'.le
  refine hn (z + j * leastPositive (S n)) ((S n).add_mem hz ?_) ?_ ?_ ?_
  · simpa only [smul_eq_mul] using (S n).nsmul_mem hmem j
  · rw [ZMod.natCast_mod]
    push_cast
    rw [hzv, hr]
  · push_cast
    linarith only [hlo, h₁, h₃]
  · push_cast
    linarith only [hhi, h₂, h₃]

/-- A filled donor block forbids each receiver residue whose reflection lands in it. -/
theorem receiverHole_reflect {P : ℝ → ℝ} {a t p : ℝ} (D : DonorGeometry U S a t p)
    (hP : StandingProfile U S P a) (hk : D.parameter = 1) (hdvd : ∀ᶠ n : ℕ in U, D.step ∣ n)
    (ha : 0 ≤ a) (hΔ : 0 ≤ D.span - D.step * p) {i j v : ℕ} {c c' : ℝ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (hmod : (i * D.residue.val + j * v) % D.step = 0)
    (hlo : (i : ℝ) * a + 2 * (D.span - D.step * p) ≤ 1 - j * c')
    (hhi : 1 - j * c ≤ (i : ℝ) * (a + D.step * p) + ((i : ℝ) - 2) * (D.span - D.step * p)) :
    ReceiverHole U S D.step v c c' := by
  have : NeZero D.step := ⟨by have := D.positive.1; omega⟩
  intro ε hε
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjε : 0 < (j : ℝ) * ε := by positivity
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hnonneg : 0 ≤ (i : ℝ) * a + 2 * (D.span - D.step * p) :=
    add_nonneg (mul_nonneg (by linarith only [hi']) ha) (by linarith only [hΔ])
  have hres : ∀ᶠ n : ℕ in U,
      (n : ZMod D.step) - (j : ZMod D.step) * (v : ZMod D.step) = (i : ZMod D.step) * D.residue := by
    have hzero : ((i * D.residue.val + j * v : ℕ) : ZMod D.step) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
    push_cast at hzero
    rw [ZMod.natCast_zmod_val] at hzero
    filter_upwards [hdvd] with n hn
    rw [(ZMod.natCast_eq_zero_iff n D.step).mpr hn]
    linear_combination -hzero
  refine D.avoids_repeated_reflection hP (h := i) (l := c + ε) (u := c' - ε) (by rw [hk]; omega)
    ?_ hres ?_ ?_
  · linarith only [hlo, hnonneg, hjε]
  · rw [hk]
    push_cast
    linarith only [hlo, hjε]
  · rw [hk]
    push_cast
    linarith only [hhi, hjε]

/-- At most `(q - p)/d + 2` members of `(p, q]` have a given residue modulo `d`. -/
theorem card_residue_le {d v p q : ℕ} (hd : 0 < d) (hpq : p ≤ q) :
    ((((Finset.Ioc p q).filter fun z => z % d = v).card : ℕ) : ℝ) ≤ ((q : ℝ) - p) / d + 2 := by
  classical
  set T := (Finset.Ioc p q).filter fun z => z % d = v
  have hcard : T.card ≤ (Finset.Icc (p / d) (q / d)).card := by
    apply Finset.card_le_card_of_injOn (· / d)
    · intro z hz
      obtain ⟨hzI, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      obtain ⟨hzl, hzu⟩ := Finset.mem_Ioc.mp hzI
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨Nat.div_le_div_right hzl.le, Nat.div_le_div_right hzu⟩)
    · intro z₁ h₁ z₂ h₂ heq
      replace h₁ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
      replace h₂ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
      have e₁ := Nat.div_add_mod z₁ d
      have e₂ := Nat.div_add_mod z₂ d
      simp only at heq
      rw [← e₁, ← e₂, heq, h₁.2, h₂.2]
  rw [Nat.card_Icc] at hcard
  have hpd : p / d ≤ q / d := Nat.div_le_div_right hpq
  have hsum : T.card + p / d ≤ q / d + 1 := by omega
  have hsum' : (T.card : ℝ) + (p / d : ℕ) ≤ (q / d : ℕ) + 1 := by exact_mod_cast hsum
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : ((q / d : ℕ) : ℝ) ≤ q / d := Nat.cast_div_le
  have hp : (p : ℝ) / d < (p / d : ℕ) + 1 := by
    rw [div_lt_iff₀ hd']
    have e : ((d * (p / d) + p % d : ℕ) : ℝ) = p := by exact_mod_cast Nat.div_add_mod p d
    have hm : ((p % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt p hd
    push_cast at e
    nlinarith only [e, hm]
  rw [sub_div]
  linarith only [hsum', hq, hp]

/-- A strip whose other residues lie in holes has at most the density of its counted residues. -/
theorem receiverHole_strip {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hd : 0 < d)
    {c c' : ℝ} (hcc : c ≤ c') (A : List ℕ) (hA : ∀ v < d, v ∉ A → ReceiverHole U S d v c c') :
    P c' - P c ≤ A.length * (c' - c) / d := by
  classical
  have hIs := hP.toIsProfile
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set L := (A.length : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hR : 0 ≤ L * (c' - c) / d := div_nonneg (mul_nonneg hL (by linarith only [hcc])) hd'.le
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := η / 2 with hεdef
  have hε : 0 < ε := half_pos hη
  by_cases hsmall : c' - ε ≤ c + ε
  · linarith only [profile_sub_le hIs hcc, hsmall, hR, hεdef]
  rw [not_le] at hsmall
  set x := c + ε with hx
  set y := c' - ε with hy
  have h₁ := profile_sub_le hIs (show c ≤ x by linarith only [hε])
  have h₂ := profile_sub_le hIs (show y ≤ c' by linarith only [hε])
  have hmid : P y - P x ≤ L * (y - x) / d := by
    by_cases hy₀ : y ≤ 0
    · rw [profile_of_nonpos hIs hy₀, profile_of_nonpos hIs (by linarith only [hy₀, hsmall])]
      exact (sub_self _).le.trans (div_nonneg (mul_nonneg hL (by linarith only [hsmall])) hd'.le)
    rw [not_le] at hy₀
    let T (n : ℕ) := (Finset.Ioc ⌊x * n⌋₊ ⌊y * n⌋₊).filter (· ∈ S n)
    have hlim : Tendsto (fun n : ℕ => ((T n).card : ℝ) / n) U (𝓝 (P y - P x)) := by
      refine ((hIs.tendsto y).sub (hIs.tendsto x)).congr fun n => ?_
      have hf := Nat.floor_mono (mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg (α := ℝ) n))
      simp only [prefixDensity, semigroupPrefixCard_eq_add (S n) hf, Nat.cast_add, add_div,
        add_sub_cancel_left, T]
    have hall : ∀ᶠ n : ℕ in U, ∀ v ∈ Finset.range d, v ∉ A → ∀ z : ℕ, z ∈ S n →
        (z : ZMod d) = v → x * n ≤ z → (z : ℝ) ≤ y * n → False := by
      rw [Filter.eventually_all_finset]
      intro v hv
      by_cases hvA : v ∈ A
      · exact Eventually.of_forall fun _ h => (h hvA).elim
      · filter_upwards [hA v (Finset.mem_range.mp hv) hvA ε hε] with n hn _
        exact hn
    have hev : ∀ᶠ n : ℕ in U, ((T n).card : ℝ) / n ≤ L * (y - x) / d + L * 3 / n := by
      filter_upwards [hall, hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hfloor : ⌊x * n⌋₊ ≤ ⌊y * n⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hsmall.le hn'.le)
      have hsub : T n ⊆ A.toFinset.biUnion fun v =>
          (Finset.Ioc ⌊x * n⌋₊ ⌊y * n⌋₊).filter fun z => z % d = v := by
        intro z hz
        obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
        obtain ⟨hzl, hzu⟩ := Finset.mem_Ioc.mp hzI
        refine Finset.mem_biUnion.mpr ⟨z % d, ?_, Finset.mem_filter.mpr ⟨hzI, rfl⟩⟩
        rw [List.mem_toFinset]
        by_contra hnot
        refine hn (z % d) (Finset.mem_range.mpr (Nat.mod_lt _ hd)) hnot z hzS
          (ZMod.natCast_mod z d).symm ?_ ?_
        · have h := Nat.lt_floor_add_one (x * n)
          have hz' : (⌊x * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hzl
          linarith only [h, hz']
        · exact (Nat.cast_le.mpr hzu).trans (Nat.floor_le (by positivity))
      have hres (v : ℕ) := card_residue_le (v := v) hd hfloor
      have hcard : ((T n).card : ℝ) ≤ A.toFinset.card * ((((⌊y * n⌋₊ : ℕ) : ℝ) - ⌊x * n⌋₊) / d + 2) := by
        have h₁ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have h₂ : ((T n).card : ℝ) ≤ ∑ v ∈ A.toFinset,
            (((Finset.Ioc ⌊x * n⌋₊ ⌊y * n⌋₊).filter fun z => z % d = v).card : ℝ) := by
          exact_mod_cast h₁
        exact h₂.trans ((Finset.sum_le_sum fun v _ => hres v).trans
          (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
      have hcardL : (A.toFinset.card : ℝ) ≤ L := Nat.cast_le.mpr (List.toFinset_card_le A)
      have hfy : (⌊y * n⌋₊ : ℝ) ≤ y * n := Nat.floor_le (by positivity)
      have hfx := Nat.lt_floor_add_one (x * n)
      have hgap : ((⌊y * n⌋₊ : ℕ) : ℝ) - ⌊x * n⌋₊ ≤ (y - x) * n + 1 := by linarith only [hfy, hfx]
      have hgap₀ : (0 : ℝ) ≤ ((⌊y * n⌋₊ : ℕ) : ℝ) - ⌊x * n⌋₊ := by
        have := (Nat.cast_le (α := ℝ)).mpr hfloor
        linarith only [this]
      have hterm : ((((⌊y * n⌋₊ : ℕ) : ℝ) - ⌊x * n⌋₊) / d + 2) ≤ (y - x) * n / d + 3 := by
        have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
        rw [div_add' _ _ _ hd'.ne', div_add' _ _ _ hd'.ne', div_le_div_iff_of_pos_right hd']
        nlinarith only [hgap, hd₁]
      have hpos : 0 ≤ ((((⌊y * n⌋₊ : ℕ) : ℝ) - ⌊x * n⌋₊) / d + 2) := by positivity
      have hfin : ((T n).card : ℝ) ≤ L * ((y - x) * n / d + 3) :=
        hcard.trans (mul_le_mul hcardL hterm hpos hL)
      rw [div_le_iff₀ hn']
      have e : (L * (y - x) / d + L * 3 / n) * n = L * ((y - x) * n / d + 3) := by
        field_simp
      rw [e]
      exact hfin
    have hlim₂ : Tendsto (fun n : ℕ => L * (y - x) / d + L * 3 / n) U (𝓝 (L * (y - x) / d + 0)) :=
      tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (L * 3)).mono_left hP.le_atTop)
    simpa only [add_zero] using le_of_tendsto_of_tendsto hlim hlim₂ hev
  have hyx : L * (y - x) / d ≤ L * (c' - c) / d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hε]) hL) hd'.le
  linarith only [h₁, h₂, hmid, hyx, hεdef]

end Hole

/-- The two diverging-order donor seams of the third high interval cannot carry
excess: the reflected receivers and the doubled windows bound the anchor mass by `B`. -/
theorem highDonorCases : HighDonorCases := by
  intro U S P a hP hS hal har hex p hpf D h hk hcases hright hleft
  have hd₀ : 0 < D.step := D.positive.1
  have : NeZero D.step := ⟨hd₀.ne'⟩
  obtain ⟨ha, -, -, hv, hg, hpair, -⟩ := highThird_pairs doubledGate hP hS hal har hex
  have hgrowth := highThird_growth doubledGate hP hS hal har hex
  have hx := Row2.minimumPeriod hP (hS.mono fun _ hn => hn.2) ha
  have hres : ∀ᶠ n : ℕ in U, (leastPositive (S n) : ZMod D.step) = (D.residue.val : ℕ) := by
    filter_upwards [D.realized] with n hn
    rw [hn, ZMod.natCast_zmod_val]
  have hstep : D.step ∣ 420 := by
    rcases hcases with ⟨hd, -⟩ | ⟨hd, -⟩ <;> rw [hd] <;> norm_num
  have hdvd : ∀ᶠ n : ℕ in U, D.step ∣ n := hS.mono fun _ hn => hstep.trans hn.1
  have hpack := D.packing
  rw [hk] at hpack
  push_cast at hpack
  have hd₁ : (1 : ℝ) ≤ D.step := by exact_mod_cast hd₀
  have hΔ : 0 ≤ D.span - D.step * p := by linarith only [hpack.1]
  have hwin (t : ℝ) : windowMass P a t = P t - P (t - a) := rfl
  have hphys : T6HighDonor.Physical D.step D.residue.val a (D.span - D.step * p)
      (a + D.step * p) P (fun v c c' => ReceiverHole U S D.step v c c') :=
    { reflect := fun i j v c c' hi hj hmod hlo hhi =>
        receiverHole_reflect D hP hk hdvd ha.le hΔ hi hj hmod hlo hhi
      union := fun _ _ _ _ _ hlt h₁ h₂ => ReceiverHole.union hlt h₁ h₂
      shrink := fun _ _ _ _ _ hc hc' h => ReceiverHole.shrink hc hc' h
      translate := fun _ _ _ _ h => ReceiverHole.translate hP.le_atTop hx hres h
      strip := fun _ _ A hcc hA => receiverHole_strip hP hd₀ hcc A hA
      zero := fun t ht => profileZeroBelowScale U S P a hP.toIsProfile hP.scale t ht
      mono := profile_monotone hP.toIsProfile
      pair := by
        rw [hwin, hwin, show anchor - 2 * a - a = 921 / 3080 - 3 * a by norm_num [anchor]; ring,
          show anchor - 2 * a = 921 / 3080 - 2 * a by norm_num [anchor],
          show anchor - a = 921 / 3080 - a by norm_num [anchor], anchor] at hpair
        exact hpair
      diag := by
        rw [hwin, show anchor - a - a = 921 / 3080 - 2 * a by norm_num [anchor]; ring,
          show anchor - a = 921 / 3080 - a by norm_num [anchor]] at hv
        exact hv
      growth := by
        rw [hwin (anchor - 3 * a), show anchor - 3 * a - a = 921 / 3080 - 4 * a by
          norm_num [anchor]; ring, show anchor - 3 * a = 921 / 3080 - 3 * a by norm_num [anchor]]
          at hgrowth
        rw [hwin (anchor - a), show anchor - a - a = 921 / 3080 - 2 * a by norm_num [anchor]; ring,
          show anchor - a = 921 / 3080 - a by norm_num [anchor],
          show anchor - 3 * a = 921 / 3080 - 3 * a by norm_num [anchor]] at hg
        linarith only [hg, hgrowth] }
  have hp₀ : benchmark - 7 * a / 8 < p := hpf
  norm_num [benchmark] at hp₀
  have hseam : T6HighDonor.Seam D.step h a (D.span - D.step * p) (a + D.step * p) :=
    { nonneg := hΔ
      top := by
        have := hpack.2.2
        norm_num [anchor] at this ⊢
        linarith only [this]
      floor := by nlinarith only [hp₀, hd₁]
      right := by linarith only [hright]
      left := by linarith only [hleft]
      packing := by linarith only [hpack.2.1] }
  have hex' : (3 / 56 : ℝ) < P (921 / 3080) := by simpa only [benchmark, anchor] using hex
  have har' : a ≤ 921 / 15400 := by norm_num [anchor] at har; exact har
  have hg' : D.residue.val < D.step := ZMod.val_lt _
  rcases hcases with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  · exact (T6HighDonor.unit_bound hd hg' hphys hseam hal har').not_gt hex'
  · exact (T6HighDonor.three_bound hd hg' hphys hseam hal har').not_gt hex'

/-- The high-scale join `[1223/29260, 151/2310]` holds on multiples of 420. -/
theorem highScaleBound : HighScaleBound := highScaleBound_of_donor highDonorCases

end Erdos361.A15
