module

public import Erdos361.Exact.FifthProfileTopsFiber
import Erdos361.Exact.FifthProfileTopsKneser
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Projected ranks for the mass layers at the fifth join -/

@[expose] public section

open Filter Finset
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Reciprocal

open Shared Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
  {e q h : ℕ} [NeZero e]

/-- Every proper missing quotient is sparse. For an index-two projection
only sparsity of the zero class is needed. -/
def FifthSparseBelow (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (e : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ∣ e → q < e → (∀ᶠ n : ℕ in U, ¬ q ∣ n) →
    ∀ c : ZMod q, (2 * q ≠ e ∨ c = 0) →
      ∀ᶠ n in U, 2 * (windowFiber (S n) (leastPositive (S n)) q ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
        leastPositive (S n) / q

omit [NeZero e] in
private theorem full_rank {m : ℕ} (hh : 5 ≤ h) (hm : h * (m - 1) + 2 ≤ e) :
    m ≤ max ((e - 2) / h + 1) (e / 16) := by
  apply le_max_of_le_left
  have hp := (Nat.le_div_iff_mul_le (show 0 < h by omega)).mpr
    (show (m - 1) * h ≤ e - 2 by rw [Nat.mul_comm]; omega)
  omega

omit [NeZero e] in
private theorem sparse_rank {m n : ℕ} (hh : 5 ≤ h) (hq : 8 ≤ q)
    (hrank : h * (m - 1) + 2 ≤ q) (hqe : q ≤ e) (hc : 2 * q * n ≤ m * e) :
    n ≤ max ((e - 2) / h + 1) (e / 16) := by
  by_cases hm : m ≤ 1
  · apply le_max_of_le_right
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 16)]
    nlinarith [Nat.mul_le_mul_right e hm, Nat.mul_le_mul_right n hq]
  have hq' : h * m ≤ 2 * q := by
    have := Nat.mul_le_mul_left h (show m ≤ 2 * (m - 1) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc] at this
    omega
  have hne : h * n ≤ e := by
    apply (Nat.mul_le_mul_left_iff (show 0 < 2 * q by omega)).mp
    calc
      _ = h * (2 * q * n) := by ac_rfl
      _ ≤ h * (m * e) := Nat.mul_le_mul_left _ hc
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hq'
  apply full_rank hh
  by_cases h₀ : n = 0
  · subst n
    simp only [Nat.zero_sub, Nat.mul_zero, zero_add]
    omega
  have := Nat.mul_le_mul_left h (show n - 1 + 1 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- Count positive labels whose least scale is below the height
permitted by an h-fold sum. -/
theorem fifth_profile_tops_layer (D : FifthProfileData U S P a s)
    (ha : a = 0) (hex : ∀ᶠ n in U, e ∣ leastPositive (S n))
    (htail : LabelTail U S e 0 0) (hsparse : FifthSparseBelow U S e)
    {μ lam : ZMod e → ℝ} (hL : LabelProfile U S (4 / 21) e μ lam)
    {b : ZMod e} (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hh : 5 ≤ h) :
    (univ.filter fun r => max 0 (4 / 21 - 1 / (h : ℝ)) < μ r).card ≤
      max ((e - 2) / h + 1) (e / 16) := by
  classical
  let A := univ.filter fun r => max 0 (4 / 21 - 1 / (h : ℝ)) < μ r
  have he := NeZero.pos e
  have hh₀ : 0 < h := by omega
  have hzero := labelTail_lowerWidth D.hP.le_atTop hL he le_rfl htail
  have h0 : (0 : ZMod e) ∈ A := by
    apply mem_filter.mpr
    have hp : (0 : ℝ) < 1 / h := by positivity
    exact ⟨mem_univ _, max_lt (by linarith [le_max_right (0 : ℝ) (4 / 21 - 0)])
      (by linarith [le_max_right (0 : ℝ) (4 / 21 - 0)])⟩
  have hA (r) (hr : r ∈ A) : 0 < μ r := (max_lt_iff.mp (mem_filter.mp hr).2).1
  have hmiss : ¬ WordSum A h b := by
    intro hm
    obtain ⟨w, hw, hw'⟩ := (mem_sumFinset_iff _ _).mp ((mem_sumFinset_iff_wordSum h0).mpr hm)
    have hrow := labelTailRow D.hP hL (by norm_num) he hb w (fun i => hA _ (hw i))
      (show (0 : ℝ) ≤ 0 from le_rfl) (by rw [hw', sub_self]; exact htail)
    have : Nonempty (Fin h) := ⟨⟨0, hh₀⟩⟩
    have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
      fun i _ => (max_lt_iff.mp (mem_filter.mp (hw i)).2).2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
      ← mul_div_assoc (h : ℝ) 1 (h : ℝ), mul_one, div_self (by positivity : (h : ℝ) ≠ 0)] at hlt
    linarith only [hlt, hrow]
  obtain ⟨q, hq, hqe, hnq, hrank⟩ := fifth_profile_tops_kneser hh₀ h0 hmiss
  rcases (Nat.le_of_dvd he hqe).eq_or_lt with heq | hlt
  · subst q
    have hid : (ZMod.cast : ZMod e → ZMod e) = id := by ext r; simp
    rw [hid, image_id] at hrank
    exact full_rank hh hrank
  have hmissq : ∀ᶠ n : ℕ in U, ¬ q ∣ n := by
    filter_upwards [hb] with n hn
    intro h
    exact hnq (by rw [← hn, ZMod.cast_natCast hqe, (ZMod.natCast_eq_zero_iff _ _).mpr h])
  have hq8 : 8 ≤ q := by
    obtain ⟨n, hn, hm⟩ := (D.hd.and hmissq).exists
    by_contra! h
    exact hm ((by interval_cases q <;> decide : q ∣ 420).trans hn)
  let π := (ZMod.cast : ZMod e → ZMod q)
  let B := A.image π
  have hcount : A.card = ∑ c ∈ B, (A.filter fun r => π r = c).card :=
    Finset.card_eq_sum_card_fiberwise (f := π) (t := B) fun _ hr => mem_image_of_mem _ hr
  have hf (c : ZMod q) (hc : 2 * q ≠ e ∨ c = 0) :
      2 * q * (A.filter fun r => π r = c).card ≤ e :=
    fifth_profile_tops_fiber D ha hex htail hL hA hqe c 2 (hsparse q hq hqe hlt hmissq c hc)
  change A.card ≤ _
  by_cases heq : 2 * q = e
  · have hb₀ : (0 : ZMod q) ∈ B := mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩
    have hc : A.card < 2 * B.card := by
      rw [hcount]
      calc
        _ < ∑ _c ∈ B, 2 := by
          apply sum_lt_sum
          · intro c _
            have h := fifth_profile_tops_fiber D ha hex htail hL hA hqe c 1 (by
              filter_upwards [hex] with n hn
              rw [one_mul]
              exact card_windowFiber_le_div hq (hqe.trans hn) _ _)
            rw [one_mul] at h
            exact (Nat.mul_le_mul_left_iff hq).mp (h.trans_eq (heq.symm.trans (Nat.mul_comm 2 q)))
          · have h := hf 0 (Or.inr rfl)
            have h1 := (Nat.mul_le_mul_left_iff (show 0 < 2 * q by omega)).mp
              (h.trans_eq (heq.symm.trans (Nat.mul_one _).symm))
            exact ⟨0, hb₀, h1.trans_lt (by decide)⟩
        _ = _ := by simp [mul_comm]
    apply full_rank hh
    have hm := Nat.mul_le_mul_left h (show A.card - 1 ≤ 2 * (B.card - 1) by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc] at hm
    change h * (B.card - 1) + 2 ≤ q at hrank
    omega
  · apply sparse_rank hh hq8 hrank hlt.le
    rw [hcount, Finset.mul_sum]
    exact (sum_le_sum (s := B) (fun c _ => hf c (Or.inl heq))).trans_eq (by simp [B, π])

end Erdos361.Reciprocal
