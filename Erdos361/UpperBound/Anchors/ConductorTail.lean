module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Hits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The last omitted multiple and its zero-label bound -/

@[expose] public section

open Filter Topology

namespace Erdos361.Anchors

open Shared

/-- A tail of multiples gives a limiting last omission and a tail at that limit. The last
omitted index is zero when all the multiples belong to the submonoid. -/
theorem exists_lastOmittedMultiple (U : Ultrafilter ℕ) {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    (he : 0 < e) (hU : (U : Filter ℕ) ≤ atTop) {C : ℝ} (hC : 0 ≤ C)
    (htail : LabelTail U S e 0 C) :
    ∃ K : ℕ → ℕ, ∃ D : ℝ, 0 ≤ D ∧ D ≤ C ∧
      Tendsto (fun n => ((e * K n : ℕ) : ℝ) / n) U (𝓝 D) ∧
      (∀ᶠ n in U, K n ≠ 0 → e * K n ∉ S n) ∧ LabelTail U S e 0 D := by
  classical
  let L (n : ℕ) := (C + 1) * n
  let J (n : ℕ) := insert 0 ((Finset.range (⌊L n⌋₊ + 1)).filter
    (fun k => e * k ∉ S n))
  let K (n : ℕ) := (J n).max' ⟨0, Finset.mem_insert_self _ _⟩
  have hK (n : ℕ) : K n = 0 ∨ e * K n ∉ S n := by
    have hm : K n ∈ J n := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact Or.inl hm
    · exact Or.inr (Finset.mem_filter.mp hm).2
  have hmax : ∀ᶠ n in U, ∀ k : ℕ, e * k ∉ S n → k ≤ K n := by
    filter_upwards [htail 1 one_pos] with n ht
    intro k hk
    have hlt : ((e * k : ℕ) : ℝ) < L n := lt_of_not_ge fun h =>
      hk (ht _ ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right e k)) h)
    have hkL : (k : ℝ) ≤ L n := by
      have hk' : k ≤ e * k := by
        simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ e from he)
      exact (Nat.cast_le.mpr hk').trans hlt.le
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hkL)), hk⟩))
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in U, ((e * K n : ℕ) : ℝ) / n ≤ C + ε := by
    filter_upwards [htail ε hε, hU (eventually_gt_atTop 0)] with n ht hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rcases hK n with hzero | hmiss
    · simpa [hzero] using add_nonneg hC hε.le
    · apply (div_le_iff₀ hn').mpr
      exact (lt_of_not_ge fun h => hmiss
        (ht _ ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right e _)) h)).le
  obtain ⟨D, hD0, _, hD⟩ := boundedTendsto U (fun n => ((e * K n : ℕ) : ℝ) / n) 0 (C + 1)
    ((hbound 1 one_pos).mono fun _ hn => ⟨by positivity, hn⟩)
  have hDC : D ≤ C := by
    by_contra! h
    have hε : 0 < (D - C) / 2 := by linarith
    linarith [le_of_tendsto_of_tendsto hD tendsto_const_nhds (hbound _ hε)]
  refine ⟨K, D, hD0, hDC, hD,
    Eventually.of_forall (fun n hn => (hK n).resolve_left hn), ?_⟩
  intro ε hε
  have hlim : ∀ᶠ n in U, ((e * K n : ℕ) : ℝ) / n < D + ε :=
    hD.eventually (gt_mem_nhds (show D < D + ε by linarith))
  filter_upwards [hlim, hmax, hU (eventually_gt_atTop 0)] with n hl hm hn
  intro z hz hbudget
  by_contra hzS
  have hdvd := (ZMod.natCast_eq_zero_iff z e).mp hz
  obtain ⟨k, rfl⟩ := hdvd
  have hle : ((e * k : ℕ) : ℝ) ≤ ((e * K n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left e (hm _ hzS))
  have hh := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hl
  exact (not_lt_of_ge hbudget) (hle.trans_lt hh)

/-- The positive zero-label prefix is the prefix in the pulled-back monoid of indices. -/
private theorem zeroLabelCard_eq {S : AddSubmonoid ℕ} {e E : ℕ} (he : 0 < e) :
    (labelMembers S E e 0).card =
      semigroupPrefixCard (S.comap (AddMonoidHom.mulLeft e)) (E / e) := by
  classical
  unfold semigroupPrefixCard
  symm
  apply Finset.card_bij (fun k _ => e * k)
  · intro k hk
    obtain ⟨hkI, hkS⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk0, hkE⟩ := Finset.mem_Icc.mp hkI
    have htop : e * k ≤ E := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le he).mp hkE
    exact mem_labelMembers.mpr ⟨Nat.mul_pos he hk0, htop, hkS, by simp [Nat.cast_mul]⟩
  · intro k _ j _ hkj
    exact Nat.eq_of_mul_eq_mul_left he hkj
  · intro z hz
    obtain ⟨hz0, hzE, hzS, hzlabel⟩ := mem_labelMembers.mp hz
    obtain ⟨k, rfl⟩ := (ZMod.natCast_eq_zero_iff z e).mp hzlabel
    have hk0 : 1 ≤ k := by
      by_contra! h
      have hk : k = 0 := by omega
      simp [hk] at hz0
    have hkE : k ≤ E / e := (Nat.le_div_iff_mul_le he).mpr (by simpa [Nat.mul_comm] using hzE)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0, hkE⟩, hzS⟩, rfl⟩

/-- Reflection in an omitted index `k` fills at most half of the sites through `k`, up to
the rounding term for the zero endpoint. -/
private theorem omittedIndex_card {R : AddSubmonoid ℕ} {k : ℕ} (hk : k ∉ R) :
    2 * semigroupPrefixCard R k ≤ k + 1 := by
  classical
  let I := Finset.range (k + 1)
  have hI (z : ℕ) (hz : z ∈ I) : z ≤ k := by simpa [I, Nat.lt_succ_iff] using hz
  have hpair := pairCount R k I hk hI
  have hleft : semigroupPrefixCard R k ≤ (I.filter (· ∈ R)).card := by
    unfold semigroupPrefixCard
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    exact Finset.mem_filter.mpr ⟨by simpa [I, Nat.lt_succ_iff] using hz.1.2, hz.2⟩
  have hright : (I.filter (· ∈ R)).card ≤ (I.filter (fun z => k - z ∈ R)).card := by
    apply Finset.card_le_card_of_injOn (fun z => k - z)
    · intro z hz
      obtain ⟨hzI, hzR⟩ := Finset.mem_filter.mp hz
      have hzle := hI z hzI
      exact Finset.mem_filter.mpr ⟨by simp [I],
        by simpa only [show k - (k - z) = z by omega] using hzR⟩
    · intro a ha b hb hab
      have ha' := hI a (Finset.mem_filter.mp ha).1
      have hb' := hI b (Finset.mem_filter.mp hb).1
      change k - a = k - b at hab
      omega
  have hcard : I.card = k + 1 := Finset.card_range _
  omega

/-- The last omitted multiple gives the zero-label mass bound at any nonnegative cutoff. -/
theorem zeroLabelMass_le_of_lastOmission {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {s D : ℝ} {e : ℕ} (he : 0 < e) (hl : l ≤ atTop) (hs : 0 ≤ s)
    {μ lam : ZMod e → ℝ} (hL : LabelProfile l S s e μ lam)
    {K : ℕ → ℕ} (hK : Tendsto (fun n => ((e * K n : ℕ) : ℝ) / n) l (𝓝 D))
    (hmiss : ∀ᶠ n in l, K n ≠ 0 → e * K n ∉ S n) :
    μ 0 + D / 2 ≤ max s D := by
  classical
  have hlim : Tendsto (fun n : ℕ => max s (((e * K n : ℕ) : ℝ) / n) + (e : ℝ) / n / 2)
      l (𝓝 (max s D)) := by
    simpa only [zero_div, add_zero] using
      ((tendsto_const_nhds (x := s)).max hK).add
        (((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl).div_const 2)
  apply le_of_tendsto_of_tendsto ((hL.mass 0).add (hK.div_const 2)) hlim
  filter_upwards [hmiss, hl (eventually_gt_atTop 0)] with n hm hn
  let R := (S n).comap (AddMonoidHom.mulLeft e)
  let E := ⌊s * n⌋₊
  let A := max (E / e) (K n)
  have hA : 2 * semigroupPrefixCard R A + K n ≤ 2 * A + 1 := by
    rw [semigroupPrefixCard_eq_add R (E' := A) (le_max_right _ _)]
    have hcount : 2 * semigroupPrefixCard R (K n) ≤ K n + 1 := by
      by_cases hk : K n = 0
      · simp [hk, semigroupPrefixCard]
      · exact omittedIndex_card (show K n ∉ R from hm hk)
    have hcard : ((Finset.Ioc (K n) A).filter (· ∈ R)).card ≤ A - K n := by
      simpa only [Nat.card_Ioc] using Finset.card_filter_le (s := Finset.Ioc (K n) A) (· ∈ R)
    have hle : K n ≤ A := le_max_right _ _
    omega
  have hcard : (labelMembers (S n) E e 0).card ≤ semigroupPrefixCard R A :=
    (zeroLabelCard_eq (S := S n) (E := E) he).trans_le
      (semigroupPrefixCard_mono R (le_max_left (E / e) (K n)))
  have hcount : 2 * (labelMembers (S n) E e 0).card + K n ≤ 2 * A + 1 := by omega
  have hcast : 2 * ((labelMembers (S n) E e 0).card : ℝ) + K n ≤ 2 * (A : ℝ) + 1 := by
    exact_mod_cast hcount
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hup : (e : ℝ) * A ≤ max s (((e * K n : ℕ) : ℝ) / n) * n := by
    rw [show A = max (E / e) (K n) from rfl, Nat.cast_max,
      mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
    apply max_le
    · calc
        (e : ℝ) * ((E / e : ℕ) : ℝ) ≤ E := by exact_mod_cast Nat.mul_div_le E e
        _ ≤ s * n := Nat.floor_le (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hn'.le
    · have hle := mul_le_mul_of_nonneg_right (le_max_right s (((e * K n : ℕ) : ℝ) / n)) hn'.le
      rw [div_mul_cancel₀ _ hn'.ne', Nat.cast_mul] at hle
      simpa only [Nat.cast_mul] using hle
  change (e * ((labelMembers (S n) E e 0).card : ℝ)) / n + ((e * K n : ℕ) : ℝ) / n / 2 ≤ _
  have hmid :
      2 * ((e : ℝ) * (labelMembers (S n) E e 0).card) + ((e * K n : ℕ) : ℝ) ≤
        2 * ((e : ℝ) * A) + e := by
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg (α := ℝ) e)]
  calc
    _ = (2 * ((e : ℝ) * (labelMembers (S n) E e 0).card) + ((e * K n : ℕ) : ℝ)) /
        (2 * n) := by field_simp
    _ ≤ (2 * ((e : ℝ) * A) + e) / (2 * n) := div_le_div_of_nonneg_right hmid (by positivity)
    _ = (e : ℝ) * A / n + (e : ℝ) / n / 2 := by field_simp
    _ ≤ _ := add_le_add ((div_le_iff₀ hn').mpr hup) le_rfl

end Erdos361.Anchors
