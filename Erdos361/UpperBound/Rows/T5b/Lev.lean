module

public import Erdos361.Certificates.LevBranches.Sound
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Translated Lev brackets of a short donor

The short donor `S_n ∩ [1, t n]` with positive mass `p = P(t)` has a limiting top `b ≤ t`, a
difference step `d` and a Lev parameter `k` with `a + k d p ≤ b ≤ a + (k + 1) d p`
(`LevLimitingBlock`). When `d` divides the class `D` of the targets, omission of `n` forbids
Lev's interval `[L_h, U_h]` to straddle `1` at every arity `h ≥ 2k` that reaches the class of
`n`: the multiples of `d`, and every arity once the donor contains `2 x_n`, since then
`d ∣ x_n`. `levScore` feeds this to the checker of `Erdos361.Certificates.LevBranches`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T5b

open Shared Certificates.LevBranches

/-- **Lev brackets of a short donor.** At a cutoff `t ≥ 0` with positive mass `P(t)`, on
targets divisible by `D`, there are a top `b ≤ t`, a difference step `d` and a Lev parameter
`k` with `a + k d P(t) ≤ b ≤ a + (k + 1) d P(t)`; when `d ∣ D`, at every arity `h ≥ 2k` with
`2a < t` or `d ∣ h`, either `L_h ≥ 1` or `U_h ≤ 1`. -/
theorem donorLev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ} {D : ℕ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, D ∣ n) (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ (b : ℝ) (d k : ℕ), 1 ≤ d ∧ 1 ≤ k ∧ b ≤ t ∧ a + k * d * P t ≤ b ∧
      b ≤ a + (k + 1) * d * P t ∧
      ∀ h : ℕ, 2 * k ≤ h → d ∣ D → (2 * a < t ∨ d ∣ h) →
        1 ≤ levL d k h b a (P t) ∨ levU d k h b a (P t) ≤ 1 := by
  classical
  have hl := hP.le_atTop
  set X : ℕ → Finset ℕ := fun n => prefixMembers (S n) ⌊t * n⌋₊ with hXdef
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
  obtain ⟨d, k, ρ, hd, hk, -, -, hType, hlo, hhi, hfill, hlim⟩ :=
    levLimitingBlock U X lo hi (P t) a w hl hext hcard hp hP.scale hw
  refine ⟨a + w, d, k, hd, hk, by linarith, by linarith [show (k : ℝ) * d = d * k by ring],
    by linarith [show ((k : ℝ) + 1) * d = d * (k + 1) by ring], fun h hh hdD hcase => ?_⟩
  by_contra! hboth
  obtain ⟨hL, hU⟩ := hboth
  -- The target is in the class `h ρ` modulo `d`.
  have hcls : ∀ᶠ n : ℕ in U, (n : ZMod d) = h * ρ := by
    rcases hcase with h2a | hdh
    · have h2 : ∀ᶠ n in U, 2 * lo n ∈ X n := by
        have hlt := (hP.scale.const_mul 2).eventually_lt hfloor h2a
        filter_upwards [hext, hlt, hl (eventually_gt_atTop 0)] with n hn hn2 hnpos
        have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
        obtain ⟨⟨hlo1, -⟩, hloS⟩ := mem_prefixMembers.mp hn.1
        rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn'] at hn2
        refine mem_prefixMembers.mpr ⟨⟨by omega, ?_⟩, two_mul (lo n) ▸ (S n).add_mem hloS hloS⟩
        exact_mod_cast hn2.le
      filter_upwards [hD, hType, h2] with n hn hT h2n
      obtain ⟨hstep, -, hρ⟩ := hT
      have hdvd : d ∣ lo n := by
        have := Finset.gcd_dvd (f := (· - lo n)) h2n
        rw [← differenceStep, hstep] at this
        simpa [two_mul] using this
      rw [← hρ, (ZMod.natCast_eq_zero_iff (lo n) d).mpr hdvd, mul_zero,
        (ZMod.natCast_eq_zero_iff n d).mpr (hdD.trans hn)]
    · filter_upwards [hD] with n hn
      rw [(ZMod.natCast_eq_zero_iff h d).mpr hdh, zero_mul,
        (ZMod.natCast_eq_zero_iff n d).mpr (hdD.trans hn)]
  set γ : ℕ → ℕ := fun n => levEndpoint ((hi n - lo n) / d) (X n).card
  have hLo := (hlim h).1.eventually (gt_mem_nhds (show
    (h : ℝ) * a + 2 * k * w - k * (k + 1) * d * P t < 1 by unfold levL at hL; linarith))
  have hHi := (hlim h).2.eventually (lt_mem_nhds (show
    1 < (h : ℝ) * a + (h - 2 * k) * w + k * (k + 1) * d * P t by unfold levU at hU; linarith))
  obtain ⟨n, hnS, hnc, hnb, hnL, hnU, hn⟩ :=
    (hP.omits.and (hcls.and ((hfill h hh).and (hLo.and (hHi.and
      (hl (eventually_gt_atTop 0))))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL' : ((h * lo n + d * γ n : ℕ) : ℝ) / n < 1 := hnL
  have hU' : 1 < ((h * hi n : ℕ) : ℝ) / n - ((d * γ n : ℕ) : ℝ) / n := hnU
  rw [div_lt_iff₀ hn', one_mul] at hL'
  rw [← sub_div, lt_div_iff₀ hn', one_mul] at hU'
  have hA : h * lo n + d * γ n ≤ n := by exact_mod_cast hL'.le
  have hZ : n + d * γ n ≤ h * hi n := by
    exact_mod_cast (show (n : ℝ) + ((d * γ n : ℕ) : ℝ) ≤ ((h * hi n : ℕ) : ℝ) by linarith)
  exact hnS (mem_of_mem_nsmul (fun z hz => (mem_prefixMembers.mp hz).2) (hnb n hnc hA hZ))

/-- **The Lev score on a box.** When a box's checks pass, a standing profile on multiples of
its class, at a point `(s, a)` of its region whose donor cutoff `t(s, a) ≥ 0` exceeds `2a`
unless the box steps by `d`, has score `rate * a + P(t(s, a)) ≤ slope * s + intercept`. -/
theorem levScore {B : Box} (hx : B.extraOK = true)
    (hs : ∀ d ∈ List.range' 1 15, B.stepOK d = true) (hmax : 1 ≤ ((B.hmax : ℝ) + 1) * B.a0.val)
    (hdrop : B.dropEight = false) {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, B.divisor ∣ n)
    (hs0 : (B.s0.val : ℝ) ≤ s) (hs1 : s ≤ B.s1.val) (ha0 : (B.a0.val : ℝ) ≤ a)
    (ha1 : a ≤ B.a1.val) (hclip : ∀ r ∈ B.clip, ∀ b p : ℝ, r.Holds ![s, b, a, p])
    (ht : 0 ≤ B.top s a) (h2a : B.stepped = false → 2 * a < B.top s a) :
    (B.rate.val : ℝ) * a + P (B.top s a) ≤ B.slope.val * s + B.intercept.val := by
  have hp0 := profile_nonneg hP.toIsProfile (B.top s a)
  rcases hp0.eq_or_lt with hp | hp
  · exact B.score_le hx hs hs0 hs1 ha0 ha1 (fun r hr => hclip r hr 0 _) hp0
      (Or.inl hp.ge)
  obtain ⟨b, d, k, hd, hk, hb, hlo, hhi, hlev⟩ := donorLev hP hD ht hp
  have hmax' : 1 ≤ ((B.hmax : ℝ) + 1) * a :=
    hmax.trans (mul_le_mul_of_nonneg_left ha0 (by positivity))
  refine B.score_le hx hs hs0 hs1 ha0 ha1 (fun r hr => hclip r hr b _) hp0
    (B.alternative_of_lev hp0 hmax' hd hk (by simp [hdrop]) hb hlo hhi fun hD0 h hh hdh => ?_)
  refine hlev h hh (Nat.dvd_of_mod_eq_zero hD0) ?_
  cases hst : B.stepped
  · exact Or.inl (h2a hst)
  · exact Or.inr (by simpa [Box.stride, hst] using hdh)

end Erdos361.T5b
