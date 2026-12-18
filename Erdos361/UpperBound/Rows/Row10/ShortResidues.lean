module

public import Erdos361.UpperBound.Rows.Row10.ShortWords
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Residue profiles for the short-prefix conductor -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row10

/-- The normalized mass `u r` and first scale `z r` of each residue of a prefix with
a conductor. The count objective uses only the nonzero labels of positive mass. -/
structure ShortResidueData (d : ℕ) [NeZero d] (c C m : ℝ) (b : ZMod d)
    (u z : ZMod d → ℝ) : Prop where
  mass_nonneg : ∀ r, 0 ≤ u r
  first_nonneg : ∀ r, 0 ≤ z r
  packing : ∀ r, u r + z r ≤ c
  total : d * m = ∑ r : ZMod d, u r
  target_absent : u b = 0
  pairs_miss : ∀ r s : ZMod d, 0 < u r → 0 < u s → r + s ≠ b
  word_bounds : ∀ rs : List (ZMod d), (∀ r ∈ rs, 0 < u r) → rs.sum = b →
    1 - C ≤ (rs.map z).sum ∧ 1 ≤ (rs.map z).sum + 2 * (c - u 0)

/-- The first member of the label, with value zero when the label is empty. -/
private noncomputable def firstLabelMember (S : AddSubmonoid ℕ) (E d : ℕ) (r : ZMod d) : ℕ := by
  classical
  exact if h : (labelMembers S E d r).Nonempty then (labelMembers S E d r).min' h else 0

/-- The first member lies at or below the cutoff. -/
private theorem firstLabelMember_le {S : AddSubmonoid ℕ} {E d : ℕ} {r : ZMod d} :
    firstLabelMember S E d r ≤ E := by
  classical
  unfold firstLabelMember
  split
  · exact (Shared.mem_labelMembers.mp (Finset.min'_mem _ _)).1.2
  · exact Nat.zero_le _

/-- In a nonempty label the first member has the required residue. -/
private theorem firstLabelMember_mem {S : AddSubmonoid ℕ} {E d : ℕ} {r : ZMod d}
    (hn : (labelMembers S E d r).Nonempty) : firstLabelMember S E d r ∈ labelMembers S E d r := by
  classical
  simpa only [firstLabelMember, dite_eq_left hn] using (labelMembers S E d r).min'_mem hn

/-- A label fits in the interval from the first member to the cutoff. -/
private theorem label_packing {S : AddSubmonoid ℕ} {E d : ℕ} {r : ZMod d} :
    (d : ℝ) * (labelMembers S E d r).card + firstLabelMember S E d r ≤ E + d := by
  have hzero := firstLabelMember_le (S := S) (E := E) (d := d) (r := r)
  classical
  have hmin (x : ℕ) (hx : x ∈ labelMembers S E d r) : firstLabelMember S E d r ≤ x := by
    have hn : (labelMembers S E d r).Nonempty := ⟨x, hx⟩
    simpa only [firstLabelMember, dite_eq_left hn] using (labelMembers S E d r).min'_le x hx
  have hpack := Shared.mul_card_le_of_modEq (F := labelMembers S E d r)
    (A := (firstLabelMember S E d r : ℤ)) (B := (E : ℤ))
    (fun x hx => ⟨by exact_mod_cast hmin x hx, by exact_mod_cast (Shared.mem_labelMembers.mp hx).1.2⟩)
    (fun x hx y hy => (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((Shared.mem_labelMembers.mp hx).2.2.trans (Shared.mem_labelMembers.mp hy).2.2.symm))
  have hzero' : (firstLabelMember S E d r : ℤ) ≤ E := by exact_mod_cast hzero
  rw [max_eq_right (by omega)] at hpack
  have hpack' : (d : ℤ) * (labelMembers S E d r).card + firstLabelMember S E d r ≤ E + d := by linarith
  exact_mod_cast hpack'

/-- Summing the residue classes counts the whole positive prefix. -/
private theorem count_all_labels (S : AddSubmonoid ℕ) (E d : ℕ) [NeZero d] :
    semigroupPrefixCard S E = ∑ r : ZMod d, (labelMembers S E d r).card := by
  classical
  unfold semigroupPrefixCard
  rw [Finset.card_eq_sum_card_fiberwise (f := fun n : ℕ => (n : ZMod d)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Shared.mem_labelMembers]
  tauto

/-- The classes of positive mass give the exact hypotheses of the short-prefix residue check. -/
theorem exists_short_residue_data {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {c C a : ℝ} {d : ℕ} [NeZero d] {b : ZMod d}
    (hP : StandingProfile U S P a) (htarget : ∀ᶠ n in (U : Filter ℕ), ((n : ℕ) : ZMod d) = b)
    (hC0 : 0 ≤ C) (hCc : C ≤ c) (hC2c : 2 * c + C ≤ 1)
    (hC : HasConductor U S d C) : ∃ u z, ShortResidueData d c C (P c) b u z := by
  classical
  let E (n : ℕ) := ⌊c * n⌋₊
  let F (r : ZMod d) (n : ℕ) := labelMembers (S n) (E n) d r
  let L (r : ZMod d) (n : ℕ) := firstLabelMember (S n) (E n) d r
  let mass (r : ZMod d) (n : ℕ) : ℝ := (d : ℝ) * (F r n).card / n
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hc0 := hC0.trans hCc
  have hE : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 c) := Shared.tendsto_div_of_abs_sub_le
    hP.le_atTop (Eventually.of_forall (Shared.abs_floor_sub_le hc0))
  have hdlim : Tendsto (fun n : ℕ => (d : ℝ) / n) U (𝓝 0) := by
    have hone := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hP.le_atTop
    simpa [div_eq_mul_inv] using hone.const_mul (d : ℝ)
  have hbound (r : ZMod d) (n : ℕ) : mass r n + (L r n : ℝ) / n ≤ (E n : ℝ) / n + d / n := by
    simp only [mass, ← add_div]
    exact div_le_div_of_nonneg_right label_packing (by positivity)
  have hsum := hE.add hdlim
  simp only [add_zero] at hsum
  have hexU (r : ZMod d) : ∃ u : ℝ, 0 ≤ u ∧ u ≤ c + 1 ∧ Tendsto (mass r) U (𝓝 u) :=
    Shared.boundedTendsto U (mass r) 0 (c + 1) (by
      filter_upwards [hsum.eventually (gt_mem_nhds (lt_add_one c))] with n hn
      exact ⟨by positivity, by linarith [hbound r n, show 0 ≤ (L r n : ℝ) / n by positivity]⟩)
  have hexZ (r : ZMod d) : ∃ z : ℝ, 0 ≤ z ∧ z ≤ c + 1 ∧
      Tendsto (fun n => (L r n : ℝ) / n) U (𝓝 z) :=
    Shared.boundedTendsto U (fun n => (L r n : ℝ) / n) 0 (c + 1) (by
      filter_upwards [hE.eventually (gt_mem_nhds (lt_add_one c))] with n hn
      exact ⟨by positivity, (div_le_div_of_nonneg_right (by exact_mod_cast firstLabelMember_le)
        (by positivity)).trans hn.le⟩)
  choose u hu0 _ hu using hexU
  choose z hz0 _ hz using hexZ
  have hpack (r : ZMod d) : u r + z r ≤ c :=
    le_of_tendsto_of_tendsto' ((hu r).add (hz r)) hsum (hbound r)
  have htot : (d : ℝ) * P c = ∑ r, u r := by
    have hsum := tendsto_finsetSum Finset.univ (fun r _ => hu r)
    apply tendsto_nhds_unique ((hP.tendsto c).const_mul (d : ℝ))
    refine hsum.congr' (Eventually.of_forall fun n => ?_)
    simp only [mass, prefixDensity, ← Finset.sum_div, ← Finset.mul_sum, ← Nat.cast_sum, mul_div_assoc]
    rw [show (∑ x : ZMod d, (F x n).card) = semigroupPrefixCard (S n) ⌊c * n⌋₊ from
      (count_all_labels (S n) (E n) d).symm]
  have hmin_mem (r : ZMod d) (hr : 0 < u r) : ∀ᶠ n in (U : Filter ℕ), L r n ∈ F r n := by
    filter_upwards [(hu r).eventually (lt_mem_nhds hr)] with n hn
    apply firstLabelMember_mem
    by_contra! hEmpty
    change (F r n) = ∅ at hEmpty
    simp [mass, hEmpty] at hn
  have hwordData (rs : List (ZMod d)) (hr : ∀ r ∈ rs, 0 < u r) :
      (∀ᶠ n in (U : Filter ℕ), (rs.map (fun r => L r n)).sum ∈ S n ∧
        ((rs.map (fun r => L r n)).sum : ZMod d) = rs.sum) ∧
      Tendsto (fun n => ((rs.map (fun r => L r n)).sum : ℝ) / n) U (𝓝 ((rs.map z).sum)) := by
    induction rs with
    | nil => exact ⟨Eventually.of_forall fun n => by simp, by simp⟩
    | cons r rs ih =>
      obtain ⟨hS, hlim⟩ := ih fun q hq => hr q (List.mem_cons_of_mem r hq)
      refine ⟨?_, ?_⟩
      · filter_upwards [hS, hmin_mem r (hr r (by simp))] with n hn hnL
        obtain ⟨-, hnS, hnr⟩ := Shared.mem_labelMembers.mp hnL
        simpa only [List.map_cons, List.sum_cons, Nat.cast_add, hnr, hn.2] using
          (show L r n + (rs.map (fun q => L q n)).sum ∈ S n ∧ r + rs.sum = r + rs.sum from
            ⟨(S n).add_mem hnS hn.1, rfl⟩)
      · simpa only [List.map_cons, List.sum_cons, Nat.cast_add, add_div] using (hz r).add hlim
  have hword (rs : List (ZMod d)) (hr : ∀ r ∈ rs, 0 < u r) (hsum : rs.sum = b) :
      1 - C ≤ (rs.map z).sum ∧ 1 ≤ (rs.map z).sum + 2 * (c - u 0) := by
    obtain ⟨hW, hWlim⟩ := hwordData rs hr
    exact shortWord_bounds hd hC0 hCc (by linarith [hpack 0, hz0 0]) hP.le_atTop hP.omits hC
      ((hW.and htarget).mono fun _ hn => ⟨hn.1.1, hn.1.2.trans (hsum.trans hn.2.symm)⟩) hWlim
      (by simpa [mass, F, E] using hu 0)
  refine ⟨u, z, hu0, hz0, hpack, htot, ?_, ?_, hword⟩
  · by_contra! hbad
    have hb : 0 < u b := lt_of_le_of_ne (hu0 b) (Ne.symm hbad)
    have h := (hword [b] (fun q hq => by simpa [List.mem_singleton.mp hq] using hb) (by simp)).1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    linarith [hpack b]
  · intro r s hr hs hrs
    have hpositive : ∀ q ∈ [r, s], 0 < u q := by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hr
      · exact hs
    have h : 1 - C ≤ z r + z s := by
      simpa using (hword [r, s] hpositive (by simpa using hrs)).1
    linarith [hpack r, hpack s]

end Erdos361.Row10
