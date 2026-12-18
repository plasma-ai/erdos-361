module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The short donor and its Lev blocks

Write `𝒟_n = S_n ∩ [1, ⌊t n⌋]` for the short donor below a cutoff `t`. When its mass `P(t)` is
positive, its least element is the least positive member `x_n`, its span has a limit `w ≤ t - a`
along the ultrafilter, and the limiting Lev block fills the class of `h ρ` modulo the difference
step between the endpoints `A_h n + o(n)` and `Z_h n - o(n)` with members of `S_n`, for every
arity `h ≥ 2 j`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

open Shared

/-- The positive members of `S` through `T`. -/
noncomputable def prefixMembers (S : AddSubmonoid ℕ) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 T).filter (· ∈ S)

/-- The members through `T` number `semigroupPrefixCard S T`. -/
theorem card_prefixMembers (S : AddSubmonoid ℕ) (T : ℕ) :
    (prefixMembers S T).card = semigroupPrefixCard S T := rfl

/-- A positive member through `T` lies in `prefixMembers S T`. -/
theorem mem_prefixMembers {S : AddSubmonoid ℕ} {T z : ℕ} :
    z ∈ prefixMembers S T ↔ (1 ≤ z ∧ z ≤ T) ∧ z ∈ S := by
  classical
  simp only [prefixMembers, Finset.mem_filter, Finset.mem_Icc]

/-- Sums of members are members. -/
theorem mem_of_mem_nsmul {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ z ∈ X, z ∈ S)
    {h z : ℕ} (hz : z ∈ h • X) : z ∈ S := by
  classical
  induction h generalizing z with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero] at hz
    exact hz ▸ S.zero_mem
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add] at hz
    obtain ⟨v, hv, w, hw, rfl⟩ := hz
    exact S.add_mem (ih hv) (hX w hw)

/-- **The short donor's Lev blocks and top.** At a cutoff `t ≥ 0` with positive mass
`p = P(t)`, there are a span limit `0 ≤ w ≤ t - a`, a difference step `d` and a Lev parameter
`j`, with `d j p ≤ w ≤ d (j + 1) p` and residue `ρ` of `x_n` modulo `d`. For each arity
`h ≥ 2 j`, `S_n` eventually contains every integer of class `h ρ` between two endpoints whose
scales are `h a + 2 j w - j (j + 1) d p` and `h a + (h - 2 j) w + j (j + 1) d p`. The top of
the short donor is eventually a member of scale tending to `a + w`, and `P(a + w) = P(t)`. -/
theorem shortDonor_levBlock_top {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ (w : ℝ) (d j : ℕ) (ρ : ZMod d), 0 ≤ w ∧ w ≤ t - a ∧ 1 ≤ d ∧ 1 ≤ j ∧
      d * j * P t ≤ w ∧ w ≤ d * (j + 1) * P t ∧
      (∀ᶠ n in U, (leastPositive (S n) : ZMod d) = ρ) ∧
      (∀ h : ℕ, 2 * j ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * j * w - j * (j + 1) * d * P t)) ∧
        Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2 * j) * w + j * (j + 1) * d * P t)) ∧
        ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) ∧
      (∀ᶠ n in U, (prefixMembers (S n) ⌊t * n⌋₊).sup id ∈ S n) ∧
      Tendsto (fun n => (((prefixMembers (S n) ⌊t * n⌋₊).sup id : ℕ) : ℝ) / n) U
        (𝓝 (a + w)) ∧ P (a + w) = P t := by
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
  obtain ⟨w, hw0, -, hw⟩ := boundedTendsto U (fun n => ((hi n - lo n : ℕ) : ℝ) / n) 0 t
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
  obtain ⟨d, j, ρ, hd, hj, -, -, hType, hlo, hhi, hfill, hlim⟩ :=
    levLimitingBlock U X lo hi (P t) a w hl hext hcard hp hP.scale hw
  -- The top: `hi n = lo n + (hi n - lo n)`, and no member lies between it and the cutoff.
  have htop : Tendsto (fun n => (hi n : ℝ) / n) U (𝓝 (a + w)) := by
    refine (hP.scale.add hw).congr' ?_
    filter_upwards [hext] with n hn
    rw [Nat.cast_sub (Finset.mem_Icc.mp (hn.2.2 hn.1)).2, ← add_div]
    simp only [lo, add_sub_cancel]
  have hcount : Tendsto (fun n => (semigroupPrefixCard (S n) (hi n) : ℝ) / n) U (𝓝 (P t)) := by
    refine hcard.congr' ?_
    filter_upwards [hext] with n hn
    have hhiT : hi n ≤ ⌊t * n⌋₊ := (mem_prefixMembers.mp hn.2.1).1.2
    have hset : prefixMembers (S n) (hi n) = X n := by
      ext z
      change z ∈ prefixMembers (S n) (hi n) ↔ z ∈ prefixMembers (S n) ⌊t * n⌋₊
      constructor
      · intro hz
        obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_prefixMembers.mp hz
        exact mem_prefixMembers.mpr ⟨⟨h₁, h₂.trans hhiT⟩, h₃⟩
      · intro hz
        exact mem_prefixMembers.mpr ⟨⟨(mem_prefixMembers.mp hz).1.1,
          (Finset.mem_Icc.mp (hn.2.2 hz)).2⟩, (mem_prefixMembers.mp hz).2⟩
    rw [← card_prefixMembers, hset]
  refine ⟨w, d, j, ρ, hw0, hwt, hd, hj, hlo, hhi, hType.mono fun _ h => h.2.2, fun h hh => ?_,
    hext.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2, htop,
    tendsto_nhds_unique (profileAlongCutoffs U S P hP.toIsProfile hi _ htop) hcount⟩
  set γ : ℕ → ℕ := fun n => levEndpoint ((hi n - lo n) / d) (X n).card
  refine ⟨fun n => ((h * lo n + d * γ n : ℕ) : ℝ),
    fun n => ((h * hi n : ℕ) : ℝ) - ((d * γ n : ℕ) : ℝ), (hlim h).1, ?_, ?_⟩
  · exact (hlim h).2.congr fun n => (sub_div _ _ _).symm
  · filter_upwards [hfill h hh] with n hn z hz hA hZ
    have hA' : h * lo n + d * γ n ≤ z := by exact_mod_cast hA
    have hZ' : z + d * γ n ≤ h * hi n := by
      have : ((z + d * γ n : ℕ) : ℝ) ≤ ((h * hi n : ℕ) : ℝ) := by push_cast at hZ ⊢; linarith
      exact_mod_cast this
    exact mem_of_mem_nsmul (fun z hz => (mem_prefixMembers.mp hz).2) (hn z hz hA' hZ')

/-- **The short donor's Lev blocks.** At a cutoff `t ≥ 0` with positive mass `p = P(t)`,
there are a span limit `0 ≤ w ≤ t - a`, a difference step `d` and a Lev parameter `j`, with
`d j p ≤ w ≤ d (j + 1) p` and residue `ρ` of `x_n` modulo `d`. For each arity `h ≥ 2 j`,
`S_n` eventually contains every integer of class `h ρ` between two endpoints whose scales
are `h a + 2 j w - j (j + 1) d p` and `h a + (h - 2 j) w + j (j + 1) d p`. -/
theorem shortDonor_levBlock {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}
    (hP : StandingProfile U S P a) (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ (w : ℝ) (d j : ℕ) (ρ : ZMod d), 0 ≤ w ∧ w ≤ t - a ∧ 1 ≤ d ∧ 1 ≤ j ∧
      d * j * P t ≤ w ∧ w ≤ d * (j + 1) * P t ∧
      (∀ᶠ n in U, (leastPositive (S n) : ZMod d) = ρ) ∧
      ∀ h : ℕ, 2 * j ≤ h → ∃ A Z : ℕ → ℝ,
        Tendsto (fun n => A n / n) U (𝓝 (h * a + 2 * j * w - j * (j + 1) * d * P t)) ∧
        Tendsto (fun n => Z n / n) U (𝓝 (h * a + (h - 2 * j) * w + j * (j + 1) * d * P t)) ∧
        ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ → A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n := by
  obtain ⟨w, d, j, ρ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := shortDonor_levBlock_top hP ht hp
  exact ⟨w, d, j, ρ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

end Erdos361
