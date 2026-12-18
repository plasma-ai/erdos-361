module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Packing with purity, and filled intervals

Count members of a prefix label by label modulo a fixed order `e`. Members of one label in an
interval of length `L n` number at most `L n / e + 1`. Label zero starts at the least positive
member, and a purity height bounds the members of every other label from below. So if the labels
lie in a support `Γ ∋ 0`, then `e P(t) ≤ (t - a)₊ + (|Γ| - 1) (t - η)₊` for a purity height `η`.

A prefix interval filled with members adds its full length to the profile. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- A natural difference with a rounded-up subtrahend is at most the clipped real
difference. -/
theorem natSub_ceil_le (T : ℕ) (c : ℝ) : ((T - ⌈c⌉₊ : ℕ) : ℝ) ≤ max 0 ((T : ℝ) - c) := by
  rcases le_total ⌈c⌉₊ T with h | h
  · rw [Nat.cast_sub h]
    exact le_max_of_le_right (by linarith [Nat.le_ceil c])
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact le_max_left _ _

/-- **Packing with purity, finite form.** If the positive members of `S` through `T` are at
least `x`, have labels in `Γ ∋ 0` modulo `e`, and exceed `c` when their label is nonzero,
then `e` times their number is at most `(T - x)₊ + e`, plus `(T - c)₊ + e` for each nonzero
label of `Γ`. -/
theorem mul_card_le_of_labels {S : AddSubmonoid ℕ} {e T x : ℕ} (he : 0 < e)
    {Γ : Finset (ZMod e)} (hΓ : (0 : ZMod e) ∈ Γ) {c : ℝ}
    (hx : ∀ z ∈ S, 0 < z → x ≤ z)
    (hlabel : ∀ z ∈ S, 0 < z → z ≤ T → (z : ZMod e) ∈ Γ)
    (hpure : ∀ z ∈ S, 0 < z → z ≤ T → (z : ZMod e) ≠ 0 → c < z) :
    (e : ℝ) * semigroupPrefixCard S T ≤
      max 0 ((T : ℝ) - x) + e + ((Γ.card : ℝ) - 1) * (max 0 ((T : ℝ) - c) + e) := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  -- Labels outside the support have no members.
  have hsum : ∑ r ∈ Γ, (labelMembers S T e r).card = semigroupPrefixCard S T := by
    rw [← sum_labelMembers_card (e := e) S T]
    refine Finset.sum_subset (Finset.subset_univ Γ) fun r _ hr => ?_
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun z hz => hr ?_)
    obtain ⟨hz1, hzT, hzS, hzr⟩ := mem_labelMembers.mp hz
    exact hzr ▸ hlabel z hzS hz1 hzT
  -- Label zero starts at `x`.
  have hzero : (e : ℝ) * (labelMembers S T e 0).card ≤ max 0 ((T : ℝ) - x) + e := by
    have h := card_mul_le_of_same_label he (labelMembers S T e 0) 0 fun z hz => by
      obtain ⟨hz1, hzT, hzS, hzr⟩ := mem_labelMembers.mp hz
      exact ⟨hx z hzS hz1, hzT, hzr⟩
    have hsub : ((T - x : ℕ) : ℝ) ≤ max 0 ((T : ℝ) - x) := by
      rcases le_total x T with hxT | hxT
      · rw [Nat.cast_sub hxT]
        exact le_max_right _ _
      · rw [Nat.sub_eq_zero_of_le hxT, Nat.cast_zero]
        exact le_max_left _ _
    have h'' : ((e * (labelMembers S T e 0).card : ℕ) : ℝ) ≤ ((T - x : ℕ) : ℝ) + e := by
      exact_mod_cast h
    push_cast at h''
    linarith
  -- Every nonzero label starts above `c`.
  have hother (r : ZMod e) (hr : r ≠ 0) :
      (e : ℝ) * (labelMembers S T e r).card ≤ max 0 ((T : ℝ) - c) + e := by
    have h := card_mul_le_of_same_label he (labelMembers S T e r) r (lo := ⌈c⌉₊) (hi := T)
      fun z hz => by
        obtain ⟨hz1, hzT, hzS, hzr⟩ := mem_labelMembers.mp hz
        exact ⟨Nat.ceil_le.mpr (hpure z hzS hz1 hzT (hzr ▸ hr)).le, hzT, hzr⟩
    have h' : ((e * (labelMembers S T e r).card : ℕ) : ℝ) ≤ ((T - ⌈c⌉₊ : ℕ) : ℝ) + e := by
      exact_mod_cast h
    push_cast at h'
    linarith [natSub_ceil_le T c]
  have hcard : ((Γ.erase 0).card : ℝ) = (Γ.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hΓ, Nat.cast_sub (Finset.card_pos.mpr ⟨0, hΓ⟩)]
    simp
  have hrest : ∑ r ∈ Γ.erase 0, (e : ℝ) * (labelMembers S T e r).card ≤
      ((Γ.card : ℝ) - 1) * (max 0 ((T : ℝ) - c) + e) := by
    refine (Finset.sum_le_sum fun r hr => hother r (Finset.ne_of_mem_erase hr)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [← hsum, ← Finset.add_sum_erase Γ _ hΓ]
  push_cast
  rw [mul_add, Finset.mul_sum]
  linarith

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Packing with purity.** If eventually the positive members of `S n` through `T n` have
labels in `Γ ∋ 0` modulo `e`, and those of nonzero label exceed `η n - θ n` with
`θ n = o(n)`, then `e P(t) ≤ (t - a)₊ + (|Γ| - 1) (t - η)₊`, where `T n / n → t`. -/
theorem mul_profile_le_of_labels (hP : StandingProfile l S P a) {e : ℕ} (he : 0 < e)
    {Γ : Finset (ZMod e)} (hΓ : (0 : ZMod e) ∈ Γ) {T : ℕ → ℕ} {t η : ℝ} {θ : ℕ → ℝ}
    (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 t))
    (hθ : Tendsto (fun n => θ n / n) l (𝓝 0))
    (hlabel : ∀ᶠ n in l, ∀ z ∈ S n, 0 < z → z ≤ T n → (z : ZMod e) ∈ Γ)
    (hpure : ∀ᶠ n in l, ∀ z ∈ S n, 0 < z → z ≤ T n → (z : ZMod e) ≠ 0 →
      η * n - θ n < z) :
    e * P t ≤ max 0 (t - a) + ((Γ.card : ℝ) - 1) * max 0 (t - η) := by
  have hcount := profileAlongCutoffs l S P hP.toIsProfile T t hT
  have hsmall : Tendsto (fun n : ℕ => (e : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hP.le_atTop
  have hrhs : Tendsto (fun n => max 0 ((T n : ℝ) / n - (leastPositive (S n) : ℝ) / n) +
      (e : ℝ) / n + ((Γ.card : ℝ) - 1) *
        (max 0 ((T n : ℝ) / n - (η - θ n / n)) + (e : ℝ) / n)) l
      (𝓝 (max 0 (t - a) + 0 + ((Γ.card : ℝ) - 1) * (max 0 (t - (η - 0)) + 0))) :=
    ((tendsto_const_nhds.max (hT.sub hP.scale)).add hsmall).add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.max
        (hT.sub (tendsto_const_nhds.sub hθ))).add hsmall))
  simp only [add_zero, sub_zero] at hrhs
  refine le_of_tendsto_of_tendsto (hcount.const_mul (e : ℝ)) hrhs ?_
  filter_upwards [hlabel, hpure, hP.le_atTop (eventually_gt_atTop 0)] with n hln hpn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfin := mul_card_le_of_labels (S := S n) (T := T n) (x := leastPositive (S n))
    (c := η * n - θ n) he hΓ (fun z hz hz0 => Nat.sInf_le ⟨hz0, hz⟩) hln hpn
  have hmax (A : ℝ) : max 0 A / n = max 0 (A / n) := by
    rw [← max_div_div_right hn'.le, zero_div]
  have hΓ1 : (0 : ℝ) ≤ (Γ.card : ℝ) - 1 := by
    have : 1 ≤ Γ.card := Finset.card_pos.mpr ⟨0, hΓ⟩
    have : (1 : ℝ) ≤ Γ.card := by exact_mod_cast this
    linarith
  have hdiv := div_le_div_of_nonneg_right hfin hn'.le
  rw [mul_div_assoc] at hdiv
  refine hdiv.trans_eq ?_
  rw [add_div, add_div, mul_div_assoc, add_div, hmax, hmax]
  congr 3 <;> [rw [sub_div]; rw [sub_div, sub_div, mul_div_cancel_right₀ _ hn'.ne']]

/-- **Filled intervals.** If eventually every integer between `A n` and `Z n` is a member, with
`A n / n → α < s ≤ σ < ζ ← Z n / n`, then the profile grows by exactly `σ - s` from `s`
to `σ`. -/
theorem profile_eq_add_of_filled (hP : IsProfile l S P) {s σ α ζ : ℝ} (hs : 0 ≤ s)
    (hsσ : s ≤ σ) {A Z : ℕ → ℝ} (hA : Tendsto (fun n => A n / n) l (𝓝 α))
    (hZ : Tendsto (fun n => Z n / n) l (𝓝 ζ)) (hα : α < s) (hζ : σ < ζ)
    (hfill : ∀ᶠ n in l, ∀ z : ℕ, A n ≤ z → (z : ℝ) ≤ Z n → z ∈ S n) :
    P σ = P s + (σ - s) := by
  classical
  have hfloor (z : ℝ) (hz : 0 ≤ z) : Tendsto (fun n : ℕ => (⌊z * n⌋₊ : ℝ) / n) l (𝓝 z) :=
    ((tendsto_nat_floor_mul_div_atTop hz).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  have hσ0 : 0 ≤ σ := hs.trans hsσ
  have hlim : Tendsto (fun n => prefixDensity (S n) n s +
      ((⌊σ * n⌋₊ : ℝ) / n - (⌊s * n⌋₊ : ℝ) / n)) l (𝓝 (P s + (σ - s))) :=
    (hP.tendsto s).add ((hfloor σ hσ0).sub (hfloor s hs))
  refine tendsto_nhds_unique (hP.tendsto σ) (hlim.congr' ?_)
  filter_upwards [hfill, hA.eventually (gt_mem_nhds hα), hZ.eventually (lt_mem_nhds hζ),
    hP.le_atTop (eventually_gt_atTop 0)] with n hfn hAn hZn hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at hAn
  rw [lt_div_iff₀ hn'] at hZn
  have hle : ⌊s * n⌋₊ ≤ ⌊σ * n⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hsσ hn'.le)
  -- Every integer of `(⌊s n⌋, ⌊σ n⌋]` is a member.
  have hIoc : (Finset.Ioc ⌊s * n⌋₊ ⌊σ * n⌋₊).filter (· ∈ S n) =
      Finset.Ioc ⌊s * n⌋₊ ⌊σ * n⌋₊ := by
    refine Finset.filter_true_of_mem fun z hz => ?_
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hz
    have hz₁' : s * n < z := by
      have := Nat.lt_floor_add_one (s * n)
      have : ((⌊s * n⌋₊ + 1 : ℕ) : ℝ) ≤ z := by exact_mod_cast hz₁
      push_cast at this
      linarith
    have hz₂' : (z : ℝ) ≤ σ * n :=
      (Nat.cast_le.mpr hz₂).trans (Nat.floor_le (mul_nonneg hσ0 hn'.le))
    exact hfn z (by linarith) (by linarith)
  have hcount := semigroupPrefixCard_eq_add (S n) hle
  rw [hIoc, Nat.card_Ioc] at hcount
  simp only [prefixDensity]
  rw [hcount, Nat.cast_add, Nat.cast_sub hle, add_div, sub_div]

end Erdos361
