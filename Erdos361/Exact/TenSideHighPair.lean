module

public import Erdos361.UpperBound.General.Windows
import all Erdos361.Exact.EighthRampPairSource
import Erdos361.Exact.TenSideHighPairDirect
import Erdos361.Exact.TenSideHighPairRank
import Erdos361.UpperBound.Anchors.A1.Doubled
import Erdos361.UpperBound.Anchors.A10.PairTail
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.RankProfilePacking
import all Erdos361.UpperBound.Rows.Row17.RankProfile
import Erdos361.UpperBound.Rows.Row19.Strips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The doubled pair at the order-ten endpoint

Lower the larger cutoff of an excessive pair just enough to make
the tail height strict. This leaves room to reduce every cost above
the minimum before applying the direct and rank certificates.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a H : ℝ}
    {e : ℕ} {b : ZMod e} {C : Finset (ZMod e)}

/-- The mixed height test comes from adding a repeated label to
the tail and testing the resulting complement against the other label. -/
private theorem ten_side_high_mixed {μ lam : ZMod e → ℝ} (hP : StandingProfile U S P a)
    (hL : LabelProfile U S (67 / 220) e μ lam) (ha : 327 / 5000 ≤ a)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hH : 0 ≤ H)
    (htail : ∀ c ∈ C, LabelTail U S e c H) (he : 0 < e)
    {x y : ZMod e} (hx : 0 < μ x) (hy : 0 < μ y) (h k : ℕ)
    (hc : b - h * x - k * y ∈ C) : 1 - H ≤ h * lam x + k * lam y := by
  have hcost : LabelCost U S e (k * y) ((k : ℝ) * lam y) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (labelCost_sum (h := k) fun _ => labelCost_of_leastScale hP.le_atTop hL hy)
  have hfill := labelTail_add_labelCost hH (htail _ hc) hcost
  rw [sub_add_cancel] at hfill
  have hk : 0 ≤ H + k * lam y := add_nonneg hH (mul_nonneg (Nat.cast_nonneg _)
    ((by linarith : 0 ≤ a).trans (labelPacking he hP (by norm_num) hL hy).2))
  have hrow := labelLeastRow (k := h) hP hL hb hx hk (by rw [nsmul_eq_mul]; exact hfill)
  linarith only [hrow]

/-- A strict tail height is incompatible with equality at the cutoff. -/
private theorem ten_side_high_tails (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 327 / 5000 ≤ a) (hm : P (67 / 220) = 3 / 55)
    (he : Odd e) (hb₀ : b ≠ 0) (hc : 0 ∈ C) (hcard : 2 * C.card + 1 = e)
    (hmiss : b ∉ C + C) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (hH : 0 ≤ H) (hbudget : H < 1 / 2 - a)
    (htail : ∀ c ∈ C, LabelTail U S e c H) : False := by
  classical
  let _ : NeZero e := ⟨he.pos.ne'⟩
  have hs : (0 : ℝ) ≤ 67 / 220 := by norm_num
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  obtain ⟨m, r, hpos, hinj, hcover, hsort⟩ := Row17.exists_sortedLabels μ lam
  have hsize := Row17.supportSize_le_of_halfTails hP hL hs (by norm_num) hb hc hcard hmiss
    (fun c h => Row19.labelTail_mono (htail c h) (by linarith)) hpos hinj
  have hpack := profileLabelMass_le_packing hP hL hs ha (by norm_num) r hpos hinj hcover
  rw [hm] at hpack
  have hmin (x : ZMod e) (hx : 0 < μ x) : 327 / 5000 ≤ lam x :=
    ha.trans (labelPacking he.pos hP hs hL hx).2
  have hw (k : ℕ) (js : Fin k → ℕ) (hjs : ∀ i, 1 ≤ js i ∧ js i ≤ m)
      (hd : ∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 105 → halfSupportRank e d ≤ ∑ i, js i * d / e) :
      1 - H ≤ ∑ i, lam (r (js i)) := by
    apply one_sub_tail_le_rankLabelScales hP hL hs hb C hc hcard hH htail r hpos hinj hsort js
      (fun i => Finset.mem_Icc.mpr (hjs i))
    intro d hd₁ hdv hne
    apply hd d hd₁ hdv
    intro hd105
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    apply hne
    rw [← hbn, ZMod.cast_natCast hdv, ZMod.natCast_eq_zero_iff]
    exact hd105.trans ((by decide : 105 ∣ 420).trans hn)
  let t := (1 / 2 + 327 / 5000) / (1 - H)
  have hH' : 0 < 1 - H := by linarith
  have ht : 0 < t := div_pos (by norm_num) hH'
  have ht' : t < 1 := (div_lt_one hH').mpr (by linarith)
  have heq : 1 / 2 + 327 / 5000 = t * (1 - H) := (div_mul_cancel₀ _ hH'.ne').symm
  let g (x : ZMod e) := max (327 / 5000) (t * lam x)
  refine ten_side_high_pair_rank (first := fun j => lam (r j)) he ht'
    (fun j hj => hmin _ (hpos j hj).2) hpack ?_ ?_
  · by_cases hdir : e = 9 ∨ e = 13
    · let L := (Finset.Icc 1 m).image r
      have hL₀ : 0 ∉ L := by
        intro h
        obtain ⟨j, hj, hj₀⟩ := Finset.mem_image.mp h
        exact (hpos j hj).1 hj₀
      have hμ (x : ZMod e) (hx : x ∈ L) : 0 < μ x := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact (hpos j hj).2
      have h9 (_ : e = 9) : ∃ x : ZMod e, b = 3 * x := by
        obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
        obtain ⟨z, rfl⟩ : 3 ∣ n := (by decide : 3 ∣ 420).trans hn
        exact ⟨z, by rw [← hbn]; push_cast; ring⟩
      have hmax (x : ZMod e) (hx : x ∈ L) : 327 / 5000 ≤ g x ∧ g x ≤ 67 / 220 := by
        have h₁ := hmin x (hμ x hx)
        have h₂ := (labelPacking he.pos hP hs hL (hμ x hx)).1
        refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
        exact (mul_lt_of_lt_one_left (by linarith) ht').le.trans (by linarith [hμ x hx])
      have hcert := ten_side_high_pair_direct hdir hb₀ h9 hc hcard hmiss hL₀ hmax (by
        intro x y hx hy h k hC
        have hrow := ten_side_high_mixed hP hL ha hb hH htail he.pos (hμ x hx) (hμ y hy) h k hC
        calc
          _ = t * (1 - H) := heq
          _ ≤ t * (h * lam x + k * lam y) := mul_le_mul_of_nonneg_left hrow ht.le
          _ = h * (t * lam x) + k * (t * lam y) := by ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg h))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg k)))
      unfold L at hcert
      rw [Finset.sum_image hinj] at hcert
      exact hcert
    have hno : ¬ e ∣ 105 := by
      intro h
      obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
      apply hb₀
      rw [← hbn, ZMod.natCast_eq_zero_iff]
      exact h.trans ((by decide : 105 ∣ 420).trans hn)
    have h11 : 11 ≤ e := by
      have hsmall : ∀ i < 11, i % 2 = 1 → ¬ i ∣ 105 → i = 9 := by decide
      by_contra! h
      exact hdir (Or.inl (hsmall e h (Nat.odd_iff.mp he) hno))
    refine A1.rank_real A1.doubledRank e he h11 (fun h => hdir (Or.inr h)) hno m
      (fun j => g (r j)) (by omega) (fun _ _ _ => le_max_left _ _) ?_ ?_
    · intro i j hi hij hj
      exact max_le_max le_rfl (mul_le_mul_of_nonneg_left
        (hsort i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj⟩) j
          (Finset.mem_Icc.mpr ⟨hi.trans hij, hj⟩) hij) ht.le)
    · intro k js hjs hd
      rw [heq]
      refine (mul_le_mul_of_nonneg_left (hw k js hjs hd) ht.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => le_max_right _ _
  · intro hm₁ hrep
    have h := hw 4 (fun _ => m) (fun _ => ⟨hm₁, le_rfl⟩) (by
      intro d hd hdv hno
      simpa [Finset.sum_const, nsmul_eq_mul] using hrep d hd hdv hno)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    linarith only [h, hbudget, ha]

/-- The doubled pair bound holds at equality for all large minima. -/
theorem ten_side_high_pair (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 327 / 5000 ≤ a) (hm : P (67 / 220) = 3 / 55) : WindowPairCap P a := by
  intro u v hu hv hbudget
  by_contra! hgt
  have ha' : 0 < a := by linarith
  have h420 := hS.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn.1
  obtain ⟨w, x, hw, hwx, hbud, hceiling, h⟩ :
      ∃ w x : ℝ, 0 ≤ w ∧ w ≤ x ∧ 2 * (w + x) ≤ 1 + a ∧
        w + x - 3 * a / 2 < 1 / 2 - a ∧ a / 2 < windowMass P a w + windowMass P a x := by
    rcases le_total u v with huv | hvu
    · exact lower_pair hP ha' hu huv hbudget (by linarith) hgt
    · exact lower_pair hP ha' hv hvu (by linarith) (by linarith) (by rwa [add_comm])
  obtain ⟨e, b, C, _, he, _, hb₀, hc, hcard, hmiss, hb, htail⟩ :=
    A10.exists_fourfoldPairTail hP (h420.mono fun _ hn => (by decide : 60 ∣ 420).trans hn)
      ha' hw hwx hbud h
  have has : a ≤ 67 / 220 := by
    by_contra! h
    linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (67 / 220) h.le]
  exact ten_side_high_tails hP h420 ha hm he hb₀ hc hcard hmiss hb
    (le_max_left 0 (w + x - 3 * a / 2)) (max_lt (by linarith) hceiling)
    (fun c hc => Row19.labelTail_mono (htail c hc) (le_max_right _ _))

end Erdos361.Reciprocal
