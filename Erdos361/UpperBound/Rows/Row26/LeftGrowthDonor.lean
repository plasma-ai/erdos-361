module

public import Erdos361.Certificates.Row26Left.GrowthDonorData
public import Erdos361.UpperBound.Rows.Row26.LeftGrowth
import Erdos361.Certificates.LevBranches.Sound
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row 26: the surviving left growth bracket

In a diverging doubling quotient, the translated Lev alternatives for the prefix through
`s - 4a` leave only difference step one, Lev parameter one, and `U₁₆ ≤ 1 ≤ L₁₇`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared Certificates Certificates.LevBranches Certificates.Row26Left

private theorem donor_lower_bound {d k h : ℕ} {b a p : ℝ} (hp : 0 ≤ p) (hk : 1 ≤ k)
    (hlo : a + k * d * p ≤ b) : (h : ℝ) * a ≤ levL d k h b a p := by
  unfold levL
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 ≤ (k : ℝ) * (b - a - k * d * p) := mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ ((k : ℝ) - 1) * (k * d * p) := mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- Under an excess checked by the rows of a stepped box, every actual Lev branch except the
unit-step bracket at arity sixteen is impossible. -/
theorem unit_bracket_of_checked_box (B : Box) (hstride : ∀ d, B.stride d = d)
    (hextra : B.extraOK = true)
    (hsteps : ∀ d ∈ List.range' 1 15, (List.range' 1 (15 / d)).all (unitGrowthFamily B d) = true)
    {s a b p : ℝ} {d k : ℕ} (ha : 0 ≤ a) (hmax : 1 ≤ ((B.hmax : ℝ) + 1) * a)
    (hp : 0 ≤ p) (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : b ≤ B.top s a)
    (hlo : a + k * d * p ≤ b) (hhi : b ≤ a + (k + 1) * d * p)
    (hlev : ∀ h : ℕ, 2 * k ≤ h → d ∣ B.divisor → d ∣ h →
      1 ≤ levL d k h b a p ∨ levU d k h b a p ≤ 1)
    (hbase : ∀ r ∈ B.base, r.Holds ![s, b, a, p]) :
    d = 1 ∧ k = 1 ∧ levU 1 1 16 b a p ≤ 1 ∧ 1 ≤ levL 1 1 17 b a p := by
  have htop : B.top s a = (B.top0.val : ℝ) + B.topS.val * s + B.topA.val * a := rfl
  have hwide {m : ℕ} (h : a + m * p ≤ B.top s a) : (B.wideRow m).Holds ![s, b, a, p] := by
    simp only [Box.wideRow, row_holds, val_nat, SQ.val_negate, SQ.val_sub, Rat.cast_neg,
      Rat.cast_sub, Bool.false_eq_true, false_implies, and_true]
    push_cast
    linarith
  have hrefute {rs : List (Row 4)} (hrs : ∀ r ∈ rs, r.Holds ![s, b, a, p])
      (hc : infeasible (rs ++ B.base) = true) : False :=
    infeasible_sound hc _ fun r h => (List.mem_append.mp h).elim (hrs r) (hbase r)
  by_cases hwide' : 16 ≤ k * d
  · have h₁ : (16 : ℝ) ≤ k * d := by exact_mod_cast hwide'
    have hw : a + 16 * p ≤ B.top s a := by nlinarith [mul_le_mul_of_nonneg_right h₁ hp]
    exact (hrefute (rs := [B.wideRow 16]) (by simp only [List.mem_singleton, forall_eq]; exact hwide hw)
      (Bool.and_eq_true_iff.mp hextra).2).elim
  have hd₁₅ : d ≤ 15 := (Nat.le_mul_of_pos_left d hk).trans (by omega)
  have hkd : k * d ≤ 15 := by omega
  have hmemk : k ∈ List.range' 1 (15 / d) :=
    List.mem_range'_1.mpr ⟨hk, by have := (Nat.le_div_iff_mul_le hd).mpr hkd; omega⟩
  have hf := List.all_eq_true.mp (hsteps d (List.mem_range'_1.mpr ⟨hd, by omega⟩)) k hmemk
  by_cases hD : B.divisor % d = 0
  swap
  · unfold unitGrowthFamily at hf
    rw [ite_eq_right hD] at hf
    exact (hrefute (rs := [B.wideRow (k * d)]) (by
      simp only [List.mem_singleton, forall_eq]
      exact hwide (by rw [Nat.cast_mul]; exact hlo.trans hb)) hf).elim
  have hdD : d ∣ B.divisor := Nat.dvd_of_mod_eq_zero hD
  unfold unitGrowthFamily at hf
  rw [ite_eq_left hD] at hf
  obtain ⟨hfirst, hseams⟩ := Bool.and_eq_true_iff.mp hf
  have hpack : ∀ r ∈ B.packRows d k, r.Holds ![s, b, a, p] := by
    intro r hr
    simp only [Box.packRows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [row_holds, val_nat, val_neg, SQ.val_negate, Rat.cast_neg,
        Bool.false_eq_true, false_implies, and_true] <;>
      push_cast <;> linarith
  have hlower {h : ℕ} (h2k : 2 * k ≤ h) (hL : 1 ≤ levL d k h b a p) :
      (levLower d k h).Holds ![s, b, a, p] := by
    have hcast : ((h - 2 * k : ℕ) : ℝ) = h - 2 * k := by
      rw [Nat.cast_sub h2k]
      push_cast
      ring
    rw [levLower, row_holds]
    simp only [val_nat, val_neg, hcast, Bool.false_eq_true, false_implies, and_true]
    unfold levL at hL
    push_cast
    linarith
  have h2k := B.le_first hd k
  have h0 : ¬1 ≤ levL d k (B.first d k) b a p := by
    intro hL
    refine hrefute (rs := [levLower d k (B.first d k)] ++ B.packRows d k) ?_ hfirst
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [List.mem_singleton.mp hr]
      exact hlower h2k hL
    · exact hpack r hr
  have hfirstD : d ∣ B.first d k := by simpa only [hstride] using B.stride_dvd_first d k
  have hex : ∃ i, 1 ≤ levL d k (B.first d k + d * i) b a p := by
    refine ⟨B.hmax + 1, hmax.trans ((mul_le_mul_of_nonneg_right ?_ ha).trans
      (donor_lower_bound hp hk hlo))⟩
    have h : B.hmax + 1 ≤ B.first d k + d * (B.hmax + 1) := by
      have := Nat.le_mul_of_pos_left (B.hmax + 1) hd
      omega
    exact_mod_cast h
  classical
  set i := Nat.find hex
  have hi : 1 ≤ levL d k (B.first d k + d * i) b a p := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro h
    rw [h, mul_zero, add_zero] at hi
    exact h0 hi
  have hprev : levL d k (B.first d k + d * (i - 1)) b a p < 1 :=
    not_le.mp (Nat.find_min hex (by omega))
  set h := B.first d k + d * (i - 1)
  have hstep : h + d = B.first d k + d * i := by
    have : d * i = d * (i - 1) + d := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]
    rw [this]
    ring
  have hh0 : B.first d k ≤ h := Nat.le_add_right _ _
  have hh : h ≤ B.hmax := by
    have hha := (donor_lower_bound (h := h) hp hk hlo).trans_lt hprev
    by_contra! hh
    have : ((B.hmax : ℝ) + 1) ≤ h := by exact_mod_cast Nat.succ_le_of_lt hh
    nlinarith [mul_le_mul_of_nonneg_right this ha]
  have hdh : d ∣ h := dvd_add hfirstD (dvd_mul_right d _)
  have hU := (hlev h (h2k.trans hh0) hdD hdh).resolve_left (not_le.mpr hprev)
  have hL : 1 ≤ levL d k (h + d) b a p := by rw [hstep]; exact hi
  have hseam := List.all_eq_true.mp hseams h (List.mem_range'_1.mpr ⟨hh0, by omega⟩)
  simp only [hstride] at hseam
  rw [Nat.mod_eq_zero_of_dvd hdh] at hseam
  simp only [bne_self_eq_false, Bool.or_false] at hseam
  rcases (Bool.or_eq_true _ _).mp hseam with hexc | hclosed
  · simp only [leftGrowthSeam, Bool.and_eq_true, beq_iff_eq] at hexc
    obtain ⟨⟨rfl, rfl⟩, h16⟩ := hexc
    rw [h16] at hU hL
    exact ⟨rfl, rfl, hU, hL⟩
  · have hcast : ((h - 2 * k : ℕ) : ℝ) = h - 2 * k := by
      rw [Nat.cast_sub (h2k.trans hh0)]
      push_cast
      ring
    refine (hrefute (rs := [levUpper d k h, levLower d k (h + d)] ++ B.packRows d k) ?_ hclosed).elim
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [levUpper, row_holds]
        simp only [val_nat, hcast, Nat.cast_one, Bool.false_eq_true, false_implies, and_true]
        unfold levU at hU
        push_cast
        linarith
      · exact hlower (by omega) hL
    · exact hpack r hr

private theorem growth_seam_of_excess {s a b p : ℝ} {d k : ℕ}
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23) (ha₀ : 91 / 1650 ≤ a) (ha₁ : a ≤ 623 / 10000)
    (hp : 0 ≤ p) (hd : 1 ≤ d) (hk : 1 ≤ k) (hb : b ≤ s - 4 * a)
    (hlo : a + k * d * p ≤ b) (hhi : b ≤ a + (k + 1) * d * p)
    (hlev : ∀ h : ℕ, 2 * k ≤ h → d ∣ 4620 → d ∣ h →
      1 ≤ levL d k h b a p ∨ levU d k h b a p ≤ 1)
    (hscore : bound s < 7 * a / 8 + p) :
    d = 1 ∧ k = 1 ∧ levU 1 1 16 b a p ≤ 1 ∧ 1 ≤ levL 1 1 17 b a p := by
  let B := leftGrowthBox
  have htop : B.top s a = s - 4 * a := by
    norm_num [B, leftGrowthBox, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  have ha : 0 ≤ a := by linarith
  unfold bound at hscore
  have hbase : ∀ r ∈ B.base, r.Holds ![s, b, a, p] := by
    intro r hr
    simp only [B, leftGrowthBox, Box.base, List.append_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [row_holds, val_nat, val_neg, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;>
      first | exact ⟨by linarith, by linarith⟩ | linarith
  have hmax : (1 : ℝ) ≤ ((B.hmax : ℝ) + 1) * a := by
    norm_num [B, leftGrowthBox]
    linarith
  exact unit_bracket_of_checked_box B (by intro q; simp [B, leftGrowthBox, Box.stride])
    leftGrowth_extra leftGrowth_steps ha hmax hp hd hk (htop.symm ▸ hb) hlo hhi hlev hbase

/-- The limiting bracket still supplies every finite sum strictly inside its endpoints. -/
theorem growth_donor_fill {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ (b : ℝ) (d k : ℕ) (ρ : ZMod d), 1 ≤ d ∧ 1 ≤ k ∧ b ≤ t ∧
      a + k * d * P t ≤ b ∧ b ≤ a + (k + 1) * d * P t ∧
      ∀ (h : ℕ), 2 * k ≤ h → ∀ α β : ℝ, levL d k h b a (P t) < α → β < levU d k h b a (P t) →
        ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → α * n ≤ z → (z : ℝ) ≤ β * n → z ∈ S n := by
  classical
  have hl := hP.le_atTop
  set X : ℕ → Finset ℕ := fun n => prefixMembers (S n) ⌊t * n⌋₊
  set lo : ℕ → ℕ := fun n => leastPositive (S n)
  set hi : ℕ → ℕ := fun n => (X n).sup id
  have hcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) := hP.tendsto t
  -- Eventually the donor is nonempty, so its extrema are the least member and its top.
  have hext : ∀ᶠ n in U, lo n ∈ X n ∧ hi n ∈ X n ∧ X n ⊆ Finset.Icc (lo n) (hi n) := by
    filter_upwards [hcard.eventually (lt_mem_nhds hp)] with n hn
    have hpos : 0 < (X n).card := by
      have h := (div_pos_iff.mp hn).resolve_right fun h => (Nat.cast_nonneg n).not_gt h.2
      exact_mod_cast h.1
    have hne : (X n).Nonempty := Finset.card_pos.mp hpos
    obtain ⟨hlo0, hloT⟩ := leastPositive_le_of_semigroupPrefixCard_pos (S := S n) hpos
    have hloS : lo n ∈ S n := by
      rcases Set.eq_empty_or_nonempty {x | 0 < x ∧ x ∈ S n} with h | h
      · simp only [leastPositive, h, Nat.sInf_empty] at hlo0
        exact absurd hlo0 (lt_irrefl 0)
      · exact (Nat.sInf_mem h).2
    refine ⟨mem_prefixMembers.mpr ⟨⟨hlo0, hloT⟩, hloS⟩, ?_, fun z hz => ?_⟩
    · simpa only [Set.image_id, Finset.mem_coe] using Finset.sup_mem_of_nonempty (f := id) hne
    · obtain ⟨⟨hz1, -⟩, hzS⟩ := mem_prefixMembers.mp hz
      exact Finset.mem_Icc.mpr ⟨Nat.sInf_le ⟨hz1, hzS⟩, Finset.le_sup (f := id) hz⟩
  -- The span is at most the cutoff, so it has a limit along the ultrafilter.
  have hspan_le : ∀ᶠ n in U, 0 ≤ ((hi n - lo n : ℕ) : ℝ) / n ∧
      ((hi n - lo n : ℕ) : ℝ) / n ≤ ((⌊t * n⌋₊ : ℝ) - lo n) / n := by
    filter_upwards [hext] with n hn
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)⟩
    have hhiT : hi n ≤ ⌊t * n⌋₊ := (mem_prefixMembers.mp hn.2.1).1.2
    have hlohi : lo n ≤ hi n := (Finset.mem_Icc.mp (hn.2.2 hn.1)).2
    rw [Nat.cast_sub hlohi]
    have : (hi n : ℝ) ≤ ⌊t * n⌋₊ := by exact_mod_cast hhiT
    linarith
  obtain ⟨w, -, -, hw⟩ := boundedTendsto U (fun n => ((hi n - lo n : ℕ) : ℝ) / n) 0 t
    (by
      filter_upwards [hspan_le, hl (eventually_gt_atTop 0)] with n hn hnpos
      refine ⟨hn.1, hn.2.trans ?_⟩
      have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
      rw [div_le_iff₀ hn']
      have := Nat.floor_le (mul_nonneg ht hn'.le)
      have : (0 : ℝ) ≤ lo n := Nat.cast_nonneg _
      linarith)
  have hfloor : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) U (𝓝 t) :=
    ((tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop).mono_left hl
  have hwt : w ≤ t - a := by
    refine le_of_tendsto_of_tendsto hw (hfloor.sub hP.scale) ?_
    filter_upwards [hspan_le] with n hn
    rw [← sub_div]
    exact hn.2
  obtain ⟨d, k, ρ, hd, hk, -, -, _, hlo, hhi, hfill, hlim⟩ :=
    levLimitingBlock U X lo hi (P t) a w hl hext hcard hp hP.scale hw
  refine ⟨a + w, d, k, ρ, hd, hk, by linarith, by linarith [show (k : ℝ) * d = d * k by ring],
    by linarith [show ((k : ℝ) + 1) * d = d * (k + 1) by ring], ?_⟩
  intro h hh α β hα hβ
  have hLo := (hlim h).1.eventually (gt_mem_nhds (show
    (h : ℝ) * a + 2 * k * w - k * (k + 1) * d * P t < α by unfold levL at hα; linarith))
  have hHi := (hlim h).2.eventually (lt_mem_nhds (show
    β < (h : ℝ) * a + (h - 2 * k) * w + k * (k + 1) * d * P t by unfold levU at hβ; linarith))
  filter_upwards [hfill h hh, hLo, hHi, hl (eventually_gt_atTop 0)] with n hn hnl hnu hn₀
  intro z hz hzl hzu
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  let γ := levEndpoint ((hi n - lo n) / d) (X n).card
  change ((h * lo n + d * γ : ℕ) : ℝ) / n < α at hnl
  change β < ((h * hi n : ℕ) : ℝ) / n - ((d * γ : ℕ) : ℝ) / n at hnu
  rw [div_lt_iff₀ hn'] at hnl
  rw [← sub_div, lt_div_iff₀ hn'] at hnu
  have hz₁ : h * lo n + d * γ ≤ z := by exact_mod_cast (hnl.le.trans hzl)
  have hz₂ : z + d * γ ≤ h * hi n := by
    exact_mod_cast (show (z : ℝ) + ((d * γ : ℕ) : ℝ) ≤ ((h * hi n : ℕ) : ℝ) by linarith)
  exact mem_of_mem_nsmul (fun z hz => (mem_prefixMembers.mp hz).2) (hn z hz hz₁ hz₂)

/-- After the difference step and Lev parameter are both one, the finite fills are unrestricted
by a residue condition. -/
def LeftUnitFills (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (a b p : ℝ) : Prop :=
  ∀ (h : ℕ), 2 ≤ h → ∀ α β : ℝ, levL 1 1 h b a p < α → β < levU 1 1 h b a p →
    ∀ᶠ n : ℕ in U, ∀ z : ℕ, α * n ≤ z → (z : ℝ) ≤ β * n → z ∈ S n

/-- A point is excluded when the complement of its `g` copies falls strictly inside a
unit-step donor interval. -/
theorem leftUnit_excludes {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b p u v : ℝ} {h g : ℕ} (hP : StandingProfile U S P a) (hfill : LeftUnitFills U S a b p)
    (hh : 2 ≤ h) (hgv : (g : ℝ) * v ≤ 1)
    (hlo : levL 1 1 h b a p < 1 - g * v) (hhi : 1 - g * u < levU 1 1 h b a p) :
    ∀ᶠ n in U, ∀ z ∈ S n, u * n ≤ z → (z : ℝ) ≤ v * n → False := by
  filter_upwards [hfill h hh (1 - g * v) (1 - g * u) hlo hhi, hP.omits] with n hn hmiss
  intro z hz hzu hzv
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hl := mul_le_mul_of_nonneg_left hzu hg
  have hr := mul_le_mul_of_nonneg_left hzv hg
  have hzn : g * z ≤ n := by
    exact_mod_cast (show (g : ℝ) * z ≤ n by
      have h := mul_le_mul_of_nonneg_right hgv (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [hr, h])
  have hcomp := hn (n - g * z)
    (by rw [Nat.cast_sub hzn]; push_cast; nlinarith only [hr])
    (by rw [Nat.cast_sub hzn]; push_cast; nlinarith only [hl])
  have hmul : g * z ∈ S n := by
    rw [← smul_eq_mul]
    exact AddSubmonoid.nsmul_mem _ hz g
  have hsum := (S n).add_mem hcomp hmul
  rw [Nat.sub_add_cancel hzn] at hsum
  exact hmiss hsum

private theorem profile_eq_of_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u v : ℝ} (hP : StandingProfile U S P a)
    (huv : u ≤ v) (hv : 0 ≤ v)
    (hex : ∀ᶠ n in U, ∀ z ∈ S n, u * n ≤ z → (z : ℝ) ≤ v * n → False) : P v = P u := by
  classical
  refine tendsto_nhds_unique (hP.tendsto v) ((hP.tendsto u).congr' ?_)
  filter_upwards [hex] with n hn
  have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg n))
  have hzero : ((Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊).filter (· ∈ S n)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzl, hzr⟩ := Finset.mem_Ioc.mp hzI
    exact hn z hzS
      ((Nat.lt_floor_add_one (u * n)).le.trans (by exact_mod_cast Nat.succ_le_of_lt hzl))
      ((Nat.cast_le.mpr hzr).trans (Nat.floor_le (mul_nonneg hv (Nat.cast_nonneg n))))
  unfold prefixDensity
  rw [semigroupPrefixCard_eq_add (S n) hfloor, hzero, add_zero]

/-- A reflected unit-step donor interval contributes no profile mass. -/
theorem leftUnit_profile_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b p u v : ℝ} {h g : ℕ} (hP : StandingProfile U S P a) (hfill : LeftUnitFills U S a b p)
    (huv : u ≤ v) (hv : 0 ≤ v) (hh : 2 ≤ h) (hgv : (g : ℝ) * v ≤ 1)
    (hlo : levL 1 1 h b a p < 1 - g * v) (hhi : 1 - g * u < levU 1 1 h b a p) :
    P v = P u :=
  profile_eq_of_excluded hP huv hv (leftUnit_excludes hP hfill hh hgv hlo hhi)

/-- The upward least-period translates of an excluded interval also give a profile hole. -/
theorem leftUnit_shifted_profile_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b p u v L R : ℝ} {h g j : ℕ} (hP : StandingProfile U S P a)
    (hfill : LeftUnitFills U S a b p) (ha : 0 < a) (huv : u ≤ v) (hv : 0 ≤ v)
    (hL : L < u + j * a) (hR : v + j * a < R) (hh : 2 ≤ h) (hgv : (g : ℝ) * R ≤ 1)
    (hlo : levL 1 1 h b a p < 1 - g * R) (hhi : 1 - g * L < levU 1 1 h b a p) :
    P v = P u := by
  have hx := leastPositive_actualPeriod hP ha
  have hL' : L - u < (j : ℝ) * a := by linarith
  have hR' : (j : ℝ) * a < R - v := by linarith
  have hlim : Tendsto (fun n : ℕ => (j : ℝ) * (leastPositive (S n) : ℝ) / n) U
      (𝓝 ((j : ℝ) * a)) := by
    simpa only [mul_div_assoc] using hx.tendsto.const_mul (j : ℝ)
  refine profile_eq_of_excluded hP huv hv ?_
  filter_upwards [leftUnit_excludes hP hfill hh hgv hlo hhi, hx.mem,
      hlim.eventually (lt_mem_nhds hL'), hlim.eventually (gt_mem_nhds hR'),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hxS hLn hRn hn₀
  intro z hz hzL hzR
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hl := (lt_div_iff₀ hnpos).mp hLn
  have hr := (div_lt_iff₀ hnpos).mp hRn
  apply hn (z + j * leastPositive (S n))
  · exact (S n).add_mem hz (by simpa only [smul_eq_mul] using (S n).nsmul_mem hxS j)
  · push_cast
    nlinarith only [hl, hzL]
  · push_cast
    nlinarith only [hr, hzR]

/-- The remaining unit-step physical donor, with the bracket and packing bounds it supplies. -/
def LeftGrowthUnitDonor (s lo : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a b : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → lo < a → a < 596 / 9867 →
    5 * a < s → bound s < P s → WindowPairCapUpTo P a s →
    2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a)) →
    bound s < 7 * a / 8 + P (s - 4 * a) →
    a + P (s - 4 * a) ≤ b → b ≤ a + 2 * P (s - 4 * a) → b ≤ s - 4 * a →
    levU 1 1 16 b a (P (s - 4 * a)) ≤ 1 → 1 ≤ levL 1 1 17 b a (P (s - 4 * a)) →
    LeftUnitFills U S a b (P (s - 4 * a)) → P s ≤ bound s

/-- All other positive-donor brackets are ruled out. -/
theorem leftGrowthDonor_of_unit {s : ℝ} (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 7 / 23)
    (hunit : LeftGrowthUnitDonor s 0) : LeftGrowthDonor s := by
  intro U S P a hP hD ha₀ ha₁ hlarge hex hpair hgrow hscore
  have hp : 0 < P (s - 4 * a) := by unfold bound at hscore; linarith
  obtain ⟨b, d, k, ρ, hd, hk, hb, hlo, hhi, hfill⟩ :=
    growth_donor_fill hP (by linarith : 0 ≤ s - 4 * a) hp
  have hlev (h : ℕ) (hh : 2 * k ≤ h) (hdiv : d ∣ 4620) (hdh : d ∣ h) :
      1 ≤ levL d k h b a (P (s - 4 * a)) ∨ levU d k h b a (P (s - 4 * a)) ≤ 1 := by
    by_contra! hbad
    obtain ⟨n, hn, hnd, hmiss⟩ := ((hfill h hh 1 1 hbad.1 hbad.2).and (hD.and hP.omits)).exists
    have hρ : (n : ZMod d) = (h : ZMod d) * ρ := by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hnd),
        (ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul]
    exact hmiss (hn n hρ (by simp) (by simp))
  obtain ⟨rfl, rfl, hU, hL⟩ := growth_seam_of_excess hs₀ hs₁ ha₀ ha₁ hp.le hd hk hb hlo hhi
    hlev hscore
  push_cast at hlo hhi
  norm_num at hlo hhi
  have haTop : a < 596 / 9867 := by unfold bound at hscore; linarith
  refine hunit U S P a b hP hD (by linarith) haTop hlarge hex hpair hgrow hscore (by linarith)
    (by linarith) hb hU hL ?_
  intro h hh α β hα hβ
  filter_upwards [hfill h (by omega) α β hα hβ] with n hn z hzl hzu
  exact hn z (Subsingleton.elim _ _) hzl hzu

end Erdos361.Row26
