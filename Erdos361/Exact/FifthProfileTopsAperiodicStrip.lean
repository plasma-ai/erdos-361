module

public import Erdos361.Exact.FifthProfileData
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.General.Fibers
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality in a pair of strips at the fifth join

The two fibers together occupy at most one copy of the available
phases. The last incomplete period therefore costs at most half a
period above its width. Equality on the whole prefix forces zero
minimum scale and persists at every smaller cutoff.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared Certificates.LowBandsDense

/-- Count the two classes above T, starting at the common lower edge L.
The final incomplete block costs at most its length plus half a period. -/
private theorem fifth_pair_strip_finite {S : AddSubmonoid ℕ} {x d E T L : ℕ} {j : ZMod d}
    (hxS : x ∈ S) (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x) (hle : L ≤ E)
    (hcut : ∀ y ∈ S, T < y → L ≤ y)
    (hfib : (windowFiber S x d E 0).card + (windowFiber S x d E j).card ≤ x / d) :
    2 * (d * (labelMembers S E d 0).card + d * (labelMembers S E d j).card) + 2 * L ≤
      2 * (d * (labelMembers S T d 0).card + d * (labelMembers S T d j).card) +
        2 * E + x + 2 * d := by
  classical
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    have hwin (H : ℕ) (hH : ∀ y ∈ S, H < y → E < y + x) (c : ZMod d) :
        d * (labelMembers S E d c).card ≤
          d * (labelMembers S H d c).card + d * (windowFiber S x d E c).card := by
      have hsub : labelMembers S E d c ⊆ labelMembers S H d c ∪ windowFiber S x d E c := by
        intro y hy
        obtain ⟨hy₁, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
        rcases le_or_gt y H with h | h
        · exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨hy₁, h, hyS, hyc⟩)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨mem_lastWindow.mpr ⟨hyE, hH y hyS h⟩, hyc, hyS⟩)
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left d ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
    have hsum := Nat.mul_le_mul_left d hfib
    rw [Nat.mul_add, Nat.mul_div_cancel' hdx] at hsum
    rcases lt_or_ge E (L + x) with hE | hE
    · have hH : ∀ y ∈ S, T < y → E < y + x := by
        intro y hy h
        have := hcut y hy h
        omega
      have hlen (c : ZMod d) : d * (labelMembers S E d c).card ≤
          d * (labelMembers S T d c).card + (E - L + d) := by
        let F := (labelMembers S E d c).filter fun y => T < y
        have hsub : labelMembers S E d c ⊆ labelMembers S T d c ∪ F := by
          intro y hy
          rcases le_or_gt y T with h | h
          · obtain ⟨hy₁, _, hyS, hyc⟩ := mem_labelMembers.mp hy
            exact Finset.mem_union_left _ (mem_labelMembers.mpr ⟨hy₁, h, hyS, hyc⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
        have hf : d * F.card ≤ E - L + d := by
          apply card_mul_le_of_same_label hd F c
          intro y hy
          obtain ⟨hy, hyT⟩ := Finset.mem_filter.mp hy
          obtain ⟨_, hyE, hyS, hyc⟩ := mem_labelMembers.mp hy
          exact ⟨hcut y hyS hyT, hyE, hyc⟩
        have h := Nat.mul_le_mul_left d
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        rw [Nat.mul_add] at h
        omega
      have h₀ := hwin T hH 0
      have hj := hwin T hH j
      have hl₀ := hlen 0
      have hlj := hlen j
      omega
    · have hrec := ih (E - x) (by omega) (by omega)
        ((add_le_add (windowFiber_card_mono_cutoff hxS hx hdx (Nat.sub_le E x) 0)
          (windowFiber_card_mono_cutoff hxS hx hdx (Nat.sub_le E x) j)).trans hfib)
      have h₀ := hwin (E - x) (by intros; omega) 0
      have hj := hwin (E - x) (by intros; omega) j
      omega

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Three labels completing the target prevent the two fibers from
occupying more than a period between them. -/
private theorem fifth_pair_fibers (D : FifthProfileData U S P a s) {d : ℕ} [NeZero d]
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) {A : Finset (ZMod d)}
    (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊ = A)
    (j : ZMod d) (hw : ∀ᶠ n : ℕ in U, WordSum A 3 ((n : ZMod d) - j)) :
    ∀ᶠ n in U, (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ 0).card +
        (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ j).card ≤
      leastPositive (S n) / d := by
  filter_upwards [D.hP.omits, D.hx, hdvd, hA, hw] with n hn hx hdx hAn hwn
  set E := ⌊(4 / 21 : ℝ) * n⌋₊
  have hE : 5 * E ≤ n := by
    have hfloor : (E : ℝ) ≤ 4 / 21 * n :=
      Nat.floor_le (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
    exact_mod_cast (show (5 : ℝ) * E ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨w, hlen, hmem, hsum⟩ := hwn
  obtain ⟨v, hvlen, hvm, hvs⟩ := exists_members_of_rowWord (S := S n) (Y := E) w
    fun q hq => hAn ▸ hmem q hq
  have hv : v.sum ≤ 3 * E := by
    have h := List.sum_le_length_nsmul v E fun y hy => (hvm y hy).1
    rw [smul_eq_mul, hvlen] at h
    exact h.trans (Nat.mul_le_mul_right E hlen)
  have hvn : v.sum ≤ n := by omega
  by_contra! hfib
  have hz : n - v.sum ∈ S n := by
    refine mem_of_halfFull_windowFibers (leastPositive_mem hx) hx (NeZero.pos d) hdx hfib
      ?_ (by omega)
    rw [Nat.cast_sub hvn, hvs, hsum, sub_sub_cancel, zero_add]
  have hit := (S n).add_mem hz ((S n).list_sum_mem fun y hy => (hvm y hy).2)
  rw [Nat.sub_add_cancel hvn] at hit
  exact hn hit

/-- A lower edge for both classes on the portion above a smaller cutoff
gives a bound on their combined increase. -/
private theorem fifth_pair_strip (D : FifthProfileData U S P a s) {d : ℕ} [NeZero d]
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) {μ z : ZMod d → ℝ}
    (hL : LabelProfile U S (4 / 21) d μ z) (j : ZMod d)
    (hfib : ∀ᶠ n in U, (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ 0).card +
        (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ j).card ≤
      leastPositive (S n) / d) {t b : ℝ} {ν w : ZMod d → ℝ}
    (hK : LabelProfile U S t d ν w) {L : ℕ → ℕ}
    (hlim : Tendsto (fun n => (L n : ℝ) / n) U (𝓝 b))
    (hcut : ∀ᶠ n in U, L n ≤ ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      ∀ y ∈ S n, ⌊t * n⌋₊ < y → L n ≤ y) :
    2 * (μ 0 + μ j) + 2 * b ≤ 2 * (ν 0 + ν j) + 2 * (4 / 21) + a := by
  have hE := tendsto_floor_mul_div D.hP.le_atTop (by norm_num : (0 : ℝ) ≤ 4 / 21)
  have hrem := (tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ))).mono_left D.hP.le_atTop
  rw [← add_zero (2 * (ν 0 + ν j) + 2 * (4 / 21) + a)]
  apply le_of_tendsto_of_tendsto ((((hL.mass 0).add (hL.mass j)).const_mul 2).add
    (hlim.const_mul 2)) ((((((hK.mass 0).add (hK.mass j)).const_mul 2).add
    (hE.const_mul 2)).add D.hP.scale).add hrem)
  filter_upwards [D.hx, hdvd, hfib, hcut] with n hx hdx hf hn
  have h := fifth_pair_strip_finite (leastPositive_mem hx) hx (NeZero.pos d) hdx hn.1 hn.2 hf
  simp only [← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast h

/-- Saturation at the join forces zero minimum scale and saturation
at every smaller cutoff. -/
theorem fifth_profile_tops_pair_capacity (D : FifthProfileData U S P a s) {d : ℕ} [NeZero d]
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) {μ z : ZMod d → ℝ}
    (hL : LabelProfile U S (4 / 21) d μ z) (j : ZMod d)
    (hfib : ∀ᶠ n in U, (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ 0).card +
        (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ j).card ≤
      leastPositive (S n) / d)
    (hsat : 4 / 21 ≤ μ 0 + μ j) :
    a = 0 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 4 / 21 → ∀ μ' z' : ZMod d → ℝ,
      LabelProfile U S t d μ' z' → t ≤ μ' 0 + μ' j := by
  have hxE : ∀ᶠ n in U, leastPositive (S n) ≤ ⌊(4 / 21 : ℝ) * n⌋₊ := by
    have hN : Tendsto (fun n => (semigroupPrefixCard (S n) ⌊(4 / 21 : ℝ) * n⌋₊ : ℝ) / n)
        U (𝓝 (P (4 / 21))) := D.hP.tendsto (4 / 21)
    filter_upwards [hN.eventually (lt_mem_nhds (show 0 < P (4 / 21) by linarith [D.hj]))]
      with n hn
    have hmass : 0 < (semigroupPrefixCard (S n) ⌊(4 / 21 : ℝ) * n⌋₊ : ℝ) := by
      by_contra! h
      exact hn.not_ge (div_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _))
    exact (leastPositive_le_of_semigroupPrefixCard_pos (Nat.cast_pos.mp hmass)).2
  have ha : a = 0 := by
    obtain ⟨ν, w, hK⟩ := exists_labelProfile (S := S) U (show (0 : ℝ) ≤ 0 by norm_num) d
    have h := fifth_pair_strip D hdvd hL j hfib hK (L := fun n => leastPositive (S n))
      D.hP.scale (by
        filter_upwards [hxE] with n hn
        refine ⟨hn, fun y hy h => Nat.sInf_le ⟨?_, hy⟩⟩
        simpa using h)
    have hν (r : ZMod d) : ν r ≤ 0 :=
      (labelMass_le_width (NeZero.pos d) D.hP le_rfl hK r).trans
        (max_le le_rfl (sub_le_self 0 D.ha))
    linarith [D.ha, hν 0, hν j]
  refine ⟨ha, ?_⟩
  intro t ht hu ν w hK
  have h := fifth_pair_strip D hdvd hL j hfib hK (L := fun n => ⌊t * n⌋₊)
    (tendsto_floor_mul_div D.hP.le_atTop ht) (by
      filter_upwards with n
      exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)),
        fun _ _ h => h.le⟩)
  linarith

/-- The three-label completion supplies the capacity bound. -/
theorem fifth_profile_tops_pair (D : FifthProfileData U S P a s) {d : ℕ} [NeZero d]
    (hdvd : ∀ᶠ n in U, d ∣ leastPositive (S n)) {A : Finset (ZMod d)}
    (hA : ∀ᶠ n in U, rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊ = A)
    {μ z : ZMod d → ℝ} (hL : LabelProfile U S (4 / 21) d μ z)
    (j : ZMod d) (hw : ∀ᶠ n : ℕ in U, WordSum A 3 ((n : ZMod d) - j))
    (hsat : 4 / 21 ≤ μ 0 + μ j) :
    a = 0 ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 4 / 21 → ∀ μ' z' : ZMod d → ℝ,
      LabelProfile U S t d μ' z' → t ≤ μ' 0 + μ' j := by
  exact fifth_profile_tops_pair_capacity D hdvd hL j (fifth_pair_fibers D hdvd hA j hw) hsat

end Erdos361.Reciprocal
