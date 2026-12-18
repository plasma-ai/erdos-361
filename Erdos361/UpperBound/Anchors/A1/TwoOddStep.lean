module

public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.UpperBound.Anchors.A1.TwoLev
public import Erdos361.Certificates.TwoOddStep.Data
public import Erdos361.Certificates.TwoOddStep.Sound
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Anchor A1 with two windows: the odd step

With difference step `2` and odd `x_n`, the whole short prefix is odd and the even target `n` is
omitted. A member `z` of parity `p` with `n - k z` inside the Lev interval of an arity `h ≡ k p`
would put `n` in `S_n`. These exclusions, the scale of `x_n`, the gap above the short prefix and
its oddness leave each parity a set of segments of `[0, c]`, and the prefix mass is at most half
their total length. In each of nine rectangles of the scales of `x_n` and of the largest
short-prefix member the certificate `Erdos361.Certificates.TwoOddStep` lists the segments and
bounds that length by `2μ`; the brackets `Z_6 ≤ 1 ≤ L_8` confine the scales to the rectangles. -/

@[expose] public section

open Filter Topology
open Erdos361.Certificates.TwoOddStep (Rect Seg Reason ReasonHolds SegsHold allowedCount_eq
  segsOK_sound)

namespace Erdos361.A1

open Shared

/-- No member of `S n` of parity `p` lies in `((u + η) n, (v - η) n)`, for every `η > 0`. -/
def Forbidden (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (p : ℕ) (u v : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in U, ∀ z ∈ S n, (u + η) * n < z → (z : ℝ) < (v - η) * n →
    z % 2 = p → False

/-- Naturals of one parity in `[A, B]` number at most `(B - A)/2 + 1`. -/
theorem two_mul_card_le {F : Finset ℕ} {p : ℕ} {A B : ℝ}
    (hF : ∀ z ∈ F, A ≤ z ∧ (z : ℝ) ≤ B ∧ z % 2 = p) : 2 * (F.card : ℝ) ≤ max 0 (B - A + 2) := by
  have := mul_card_le_of_modEq (F := F) (A := ⌈A⌉) (B := ⌊B⌋) (e := 2)
    (fun z hz => ⟨Int.ceil_le.mpr (by exact_mod_cast (hF z hz).1),
      Int.le_floor.mpr (by exact_mod_cast (hF z hz).2.1)⟩)
    fun z hz z' hz' => (hF z hz).2.2.trans (hF z' hz').2.2.symm
  have h₁ : ((((2 : ℕ) : ℤ) * F.card : ℤ) : ℝ) ≤ ((max 0 (⌊B⌋ - ⌈A⌉ + ((2 : ℕ) : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast this
  push_cast at h₁
  refine h₁.trans (max_le_max le_rfl ?_)
  linarith [Int.le_ceil A, Int.floor_le B]

/-- **A segment.** If each parity is allowed (`ε = 1`) or forbidden (`ε = 0`) on `[u, v]`, then
`P(v) - P(u) ≤ (ε₀ + ε₁)(v - u)/2`. -/
theorem segment_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (ε : ℕ → ℕ)
    (hε : ∀ p < 2, ε p = 1 ∨ (ε p = 0 ∧ Forbidden U S p u v)) :
    P v - P u ≤ (ε 0 + ε 1) * (v - u) / 2 := by
  classical
  have hl := hP.le_atTop
  let X (t : ℝ) (n : ℕ) := (Finset.Icc 1 ⌊t * n⌋₊).filter (· ∈ S n)
  refine le_of_forall_pos_le_add fun η₀ hη₀ => ?_
  obtain ⟨η, hη, hηη⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η = η₀ := ⟨η₀ / 2, by positivity, by ring⟩
  -- Each parity of the members in `(u n, v n]` counts at most `ε (v - u) n/2 + η n + 3`.
  have hpar (p : ℕ) (hp : p < 2) : ∀ᶠ n : ℕ in U, 2 * ((((X v n).filter
      (fun z => ¬z ≤ ⌊u * n⌋₊)).filter (fun z => z % 2 = p)).card : ℝ) ≤
        ε p * (v - u) * n + 2 * η * n + 6 := by
    have hmid (n : ℕ) (z : ℕ) (hz : z ∈ ((X v n).filter (fun z => ¬z ≤ ⌊u * n⌋₊)).filter
        (fun z => z % 2 = p)) : u * n < z ∧ (z : ℝ) ≤ v * n ∧ z ∈ S n ∧ z % 2 = p := by
      obtain ⟨hz, hzp⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz, hzu⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      have hzv := (Finset.mem_Icc.mp hzI).2
      refine ⟨?_, ?_, hzS, hzp⟩
      · by_contra h
        push Not at h
        exact hzu (Nat.le_floor h)
      · exact (Nat.cast_le.mpr hzv).trans (Nat.floor_le (mul_nonneg (hu.trans huv) n.cast_nonneg))
    rcases hε p hp with h1 | ⟨h0, hF⟩
    · refine Eventually.of_forall fun n => ?_
      have := two_mul_card_le (p := p) (A := u * n) (B := v * n) fun z hz =>
        ⟨(hmid n z hz).1.le, (hmid n z hz).2.1, (hmid n z hz).2.2.2⟩
      rw [max_eq_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n])] at this
      rw [h1]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · filter_upwards [hF η hη] with n hn
      set M := ((X v n).filter (fun z => ¬z ≤ ⌊u * n⌋₊)).filter (fun z => z % 2 = p)
      have hsplit := Finset.card_filter_add_card_filter_not (s := M)
        (fun z : ℕ => (z : ℝ) ≤ (u + η) * n)
      have hlow := two_mul_card_le (F := M.filter (fun z : ℕ => (z : ℝ) ≤ (u + η) * n)) (p := p)
        (A := u * n) (B := (u + η) * n) fun z hz => by
          obtain ⟨hzM, hzle⟩ := Finset.mem_filter.mp hz
          exact ⟨(hmid n z hzM).1.le, hzle, (hmid n z hzM).2.2.2⟩
      have hhigh := two_mul_card_le (F := M.filter (fun z : ℕ => ¬(z : ℝ) ≤ (u + η) * n))
        (p := p) (A := (v - η) * n) (B := v * n) fun z hz => by
          obtain ⟨hzM, hzle⟩ := Finset.mem_filter.mp hz
          obtain ⟨-, hzv, hzS, hzp⟩ := hmid n z hzM
          push Not at hzle
          refine ⟨?_, hzv, hzp⟩
          by_contra h
          push Not at h
          exact hn z hzS hzle h hzp
      rw [max_eq_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n])] at hlow hhigh
      have hsplit' : (M.card : ℝ) = (M.filter (fun z : ℕ => (z : ℝ) ≤ (u + η) * n)).card +
          (M.filter (fun z : ℕ => ¬(z : ℝ) ≤ (u + η) * n)).card := by
        exact_mod_cast hsplit.symm
      rw [h0, hsplit']
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  -- The members in `(u n, v n]` are the two parities.
  have hmid : ∀ᶠ n : ℕ in U, 2 * (((X v n).card : ℝ) - (X u n).card) ≤
      (ε 0 + ε 1) * (v - u) * n + 4 * η * n + 12 := by
    filter_upwards [hpar 0 (by norm_num), hpar 1 (by norm_num)] with n h₀ h₁
    set M := (X v n).filter (fun z => ¬z ≤ ⌊u * n⌋₊)
    have hlow : (X v n).filter (fun z => z ≤ ⌊u * n⌋₊) ⊆ X u n := fun z hz => by
      obtain ⟨hz, hzu⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hzI).1, hzu⟩, hzS⟩
    have hs₁ := Finset.card_filter_add_card_filter_not (s := X v n) (fun z => z ≤ ⌊u * n⌋₊)
    have hs₂ := Finset.card_filter_add_card_filter_not (s := M) (fun z => z % 2 = 0)
    have hodd : M.filter (fun z => ¬z % 2 = 0) = M.filter (fun z => z % 2 = 1) :=
      Finset.filter_congr fun z _ => by omega
    rw [hodd] at hs₂
    have hc := Finset.card_le_card hlow
    have hs₁' : ((X v n).card : ℝ) = ((X v n).filter (fun z => z ≤ ⌊u * n⌋₊)).card + M.card := by
      exact_mod_cast hs₁.symm
    have hs₂' : (M.card : ℝ) = (M.filter (fun z => z % 2 = 0)).card +
        (M.filter (fun z => z % 2 = 1)).card := by
      exact_mod_cast hs₂.symm
    have hc' : (((X v n).filter (fun z => z ≤ ⌊u * n⌋₊)).card : ℝ) ≤ (X u n).card := by
      exact_mod_cast hc
    nlinarith
  have hXv : Tendsto (fun n => ((X v n).card : ℝ) / n) U (𝓝 (P v)) := hP.tendsto v
  have hXu : Tendsto (fun n => ((X u n).card : ℝ) / n) U (𝓝 (P u)) := hP.tendsto u
  have hlim : 2 * (P v - P u) ≤ (ε 0 + ε 1) * (v - u) + 4 * η + 0 :=
    le_of_tendsto_of_tendsto ((hXv.sub hXu).const_mul 2)
      (tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (12 : ℝ)).mono_left hl)) (by
        filter_upwards [hmid, hl (eventually_gt_atTop 0)] with n hn hn0
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [show 2 * (((X v n).card : ℝ) / n - (X u n).card / n) =
          2 * (((X v n).card : ℝ) - (X u n).card) / n by ring, div_le_iff₀ hn', add_mul,
          div_mul_cancel₀ _ hn'.ne']
        linarith)
  linarith

/-- The hypotheses of the odd step on the short prefix and its Lev intervals. -/
structure OddStepData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a b : ℝ)
    (y Γ : ℕ → ℕ) : Prop where
  profile : StandingProfile U S P a
  even : ∀ᶠ n in U, 420 ∣ n
  top : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b)
  short : ∀ᶠ n in U, ∀ z ∈ S n, 1 ≤ z → z ≤ ⌊(67 / 220 - a) * n⌋₊ → z % 2 = 1 ∧ z ≤ y n
  lev : ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, z % 2 = h % 2 →
    h * leastPositive (S n) + 2 * Γ n ≤ z → z + 2 * Γ n ≤ h * y n → z ∈ S n
  ends : ∀ h : ℕ,
    Tendsto (fun n => ((h * leastPositive (S n) + 2 * Γ n : ℕ) : ℝ) / n) U
      (𝓝 (h * a + 2 * (b - a) - 4 * P (67 / 220 - a))) ∧
    Tendsto (fun n => ((h * y n : ℕ) : ℝ) / n - ((2 * Γ n : ℕ) : ℝ) / n) U
      (𝓝 (h * a + (h - 2) * (b - a) + 4 * P (67 / 220 - a)))
  excess : 9 / 55 - a < 2 * P (67 / 220 - a)

/-- **The exclusions.** In a rectangle of the scales `a` and `b`, a checked reason forbids its
parity on its segment. -/
theorem reason_forbidden {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y Γ : ℕ → ℕ} (D : OddStepData U S P a b y Γ) (R : Rect) (hr : a ≤ R.r.val)
    (hl : (R.l.val : ℝ) ≤ a) (hbb : (R.b.val : ℝ) ≤ b) (ht : b ≤ R.t.val) {u v : ℚ}
    (hu : 0 ≤ u) {p : ℕ} {x : Reason} (hx : ReasonHolds R u v p x) (h4 : x.kind ≠ 4) :
    Forbidden U S p u v := by
  have hP := D.profile
  have hl' := hP.le_atTop
  intro η hη
  have hzpos (n z : ℕ) (hn : 0 < n) (hz : ((u : ℝ) + η) * n < z) : 1 ≤ z := by
    have : (0 : ℝ) < ((u : ℝ) + η) * n := by
      have : (0 : ℝ) ≤ u := by exact_mod_cast hu
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    exact_mod_cast (show (0 : ℝ) < z by linarith)
  rcases hx with ⟨-, hv⟩ | ⟨-, htu, hv⟩ | ⟨-, hp0, hv⟩ | ⟨-, hh, hk, hpar, htop, hlo, hhi⟩ | h4'
  · -- Below the least positive member.
    have hv' : (v : ℝ) ≤ R.l.val := by exact_mod_cast hv
    filter_upwards [hP.scale.eventually (lt_mem_nhds (show a - η < a by linarith)),
      hl' (eventually_gt_atTop 0)] with n hn hn0 z hz hzu hzv _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [lt_div_iff₀ hn'] at hn
    have hxz : (leastPositive (S n) : ℝ) ≤ z := by
      exact_mod_cast (Nat.sInf_le ⟨hzpos n z hn0 hzu, hz⟩ : leastPositive (S n) ≤ z)
    nlinarith
  · -- The gap above the short prefix.
    have htu' : (R.t.val : ℝ) ≤ u := by exact_mod_cast htu
    have hv' : (v : ℝ) ≤ 67 / 220 - R.r.val := by
      have := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at this
      linarith
    filter_upwards [D.top.eventually (gt_mem_nhds (show b < b + η by linarith)), D.short,
      hl' (eventually_gt_atTop 0)] with n hyn hshort hn0 z hz hzu hzv _
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn'] at hyn
    have hzc : z ≤ ⌊(67 / 220 - a) * n⌋₊ := Nat.le_floor (by nlinarith)
    have hzy := (hshort z hz (hzpos n z hn0 hzu) hzc).2
    have : (z : ℝ) ≤ y n := by exact_mod_cast hzy
    nlinarith
  · -- An even member of the short prefix.
    have hv' : (v : ℝ) ≤ 67 / 220 - R.r.val := by
      have := (Rat.cast_le (K := ℝ)).mpr hv
      push_cast at this
      linarith
    filter_upwards [D.short, hl' (eventually_gt_atTop 0)] with n hshort hn0 z hz hzu hzv hzp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hzc : z ≤ ⌊(67 / 220 - a) * n⌋₊ := Nat.le_floor (by nlinarith)
    have := (hshort z hz (hzpos n z hn0 hzu) hzc).1
    omega
  · -- The Lev exclusion: `n - k z` would lie in the Lev interval of `h X`.
    set h := x.h
    set k := x.k
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ hkq] at hlo
    rw [le_div_iff₀ hkq] at hhi
    have htop' : (18 / 55 : ℝ) ≤ h * R.r.val + 2 * R.t.val := by
      have := (Rat.cast_le (K := ℝ)).mpr htop
      push_cast at this
      linarith
    have hlo' : 1 - (((h : ℝ) - 2) * R.b.val + 18 / 55) ≤ u * k := by
      have := (Rat.cast_le (K := ℝ)).mpr hlo
      push_cast [Nat.cast_sub hh] at this
      linarith
    have hhi' : (v : ℝ) * k ≤ 1 - (h * R.r.val + 2 * R.t.val - 18 / 55) := by
      have := (Rat.cast_le (K := ℝ)).mpr hhi
      push_cast at this
      linarith
    have hhr : (h : ℝ) * a ≤ h * R.r.val := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    have hh2' : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hbh : ((h : ℝ) - 2) * R.b.val ≤ (h - 2) * b :=
      mul_le_mul_of_nonneg_left hbb (by linarith)
    have hL : (h : ℝ) * a + 2 * (b - a) - 4 * P (67 / 220 - a) <
        h * R.r.val + 2 * R.t.val - 18 / 55 := by
      have := D.excess
      linarith
    have hZ : ((h : ℝ) - 2) * R.b.val + 18 / 55 <
        h * a + (h - 2) * (b - a) + 4 * P (67 / 220 - a) := by
      have := D.excess
      linarith
    filter_upwards [(D.ends h).1.eventually (gt_mem_nhds hL), (D.ends h).2.eventually
      (lt_mem_nhds hZ), D.lev h hh, D.even, hP.omits, hl' (eventually_gt_atTop 0)]
      with n hlon hhin hlevn h420n hnS hn0 z hz hzu hzv hzp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn'] at hlon
    rw [← sub_div, lt_div_iff₀ hn'] at hhin
    push_cast at hlon hhin
    have hkz : (k : ℝ) * z < (k * v - k * η) * n := by
      have := mul_lt_mul_of_pos_left hzv hk'
      linarith
    have hkz' : ((k : ℝ) * u + k * η) * n < k * z := by
      have := mul_lt_mul_of_pos_left hzu hk'
      linarith
    have hvn := mul_le_mul_of_nonneg_right hhi' hn'.le
    have hun := mul_le_mul_of_nonneg_right hlo' hn'.le
    have hkη : 0 < (k : ℝ) * η * n := by positivity
    have hkn : k * z ≤ n := by
      have : (k : ℝ) * z ≤ n := by nlinarith
      exact_mod_cast this
    have hw : ((n - k * z : ℕ) : ℝ) = n - k * z := by rw [Nat.cast_sub hkn]; push_cast; ring
    have hwS := hlevn (n - k * z) (by
      have h2n : n % 2 = 0 := by omega
      have hp2 : p % 2 = p := by rw [← hzp, Nat.mod_mod]
      have hmod : (k * z) % 2 = (k * p) % 2 := by
        rw [Nat.mul_mod, hzp, Nat.mul_mod k p, hp2]
      generalize k * z = m at hkn hmod
      generalize k * p = q at hpar hmod
      omega) (by
        have : ((h * leastPositive (S n) + 2 * Γ n : ℕ) : ℝ) ≤ ((n - k * z : ℕ) : ℝ) := by
          rw [hw]
          push_cast
          linarith
        exact_mod_cast this) (by
        have : ((n - k * z + 2 * Γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub hkn]
          linarith
        exact_mod_cast this)
    have hkS : k * z ∈ S n := by
      have := (S n).nsmul_mem hz k
      rwa [smul_eq_mul] at this
    exact hnS (by
      have := (S n).add_mem hwS hkS
      rwa [Nat.sub_add_cancel hkn] at this)
  · exact absurd h4' h4

/-- **The segments.** Checked segments from `prev` to `c` bound `P(c) - P(prev)` by what is left
of the budget `μ` after `acc`. -/
theorem segs_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y Γ : ℕ → ℕ} (D : OddStepData U S P a b y Γ) (R : Rect) (hr : a ≤ R.r.val)
    (hl : (R.l.val : ℝ) ≤ a) (hbb : (R.b.val : ℝ) ≤ b) (ht : b ≤ R.t.val) (segs : List Seg) :
    ∀ prev acc : ℚ, 0 ≤ prev → SegsHold R prev acc segs →
      P (67 / 220) - P prev + acc ≤ 3 / 55 := by
  induction segs with
  | nil =>
    rintro prev acc - ⟨hprev, hacc⟩
    subst hprev
    have : (acc : ℝ) ≤ 3 / 55 := by
      have := (Rat.cast_le (K := ℝ)).mpr hacc
      push_cast at this
      exact this
    push_cast
    linarith
  | cons s rest ih =>
    rintro prev acc hprev ⟨hle, he, ho, hrest⟩
    have hnext := ih _ _ (hprev.trans hle) hrest
    rw [allowedCount_eq] at hnext
    have hseg := segment_le D.profile (u := prev) (v := s.right.val) (by exact_mod_cast hprev)
      (by exact_mod_cast hle)
      (fun p => if p = 0 then (if s.even.kind = 4 then 1 else 0) else
        (if s.odd.kind = 4 then 1 else 0)) (by
        intro p hp
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
        · by_cases h4 : s.even.kind = 4
          · exact Or.inl (by simp [h4])
          · exact Or.inr ⟨by simp [h4], reason_forbidden D R hr hl hbb ht hprev he h4⟩
        · by_cases h4 : s.odd.kind = 4
          · exact Or.inl (by simp [h4])
          · exact Or.inr ⟨by simp [h4], reason_forbidden D R hr hl hbb ht hprev ho h4⟩)
    by_cases he4 : s.even.kind = 4 <;> by_cases ho4 : s.odd.kind = 4 <;>
      simp only [he4, ho4, ↓reduceIte, one_ne_zero, Nat.cast_one, Nat.cast_zero,
        add_zero, zero_add, zero_mul, zero_div, Nat.reduceAdd] at hseg hnext <;>
      push_cast at hseg hnext <;> linarith

/-- **A rectangle.** If the scales lie in a checked rectangle, then `P(c) ≤ μ`. -/
theorem rect_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y Γ : ℕ → ℕ} (D : OddStepData U S P a b y Γ) (ha : 0 ≤ a) (R : Rect) (segs : List Seg)
    (hok : Erdos361.Certificates.TwoOddStep.segsOK R segs = true) (hr : a ≤ R.r.val)
    (hl : (R.l.val : ℝ) ≤ a) (hbb : (R.b.val : ℝ) ≤ b) (ht : b ≤ R.t.val) :
    P (67 / 220) ≤ 3 / 55 := by
  have hP0 := profileZeroBelowScale (U : Filter ℕ) S P a D.profile.toIsProfile D.profile.scale 0
    ha
  have := segs_bound D R hr hl hbb ht segs 0 0 le_rfl (segsOK_sound hok)
  push_cast at this
  linarith

/-- **The straddle.** For even `h ≥ 2` the Lev interval of `h X` cannot contain `1` in its
interior, since `n` is even and omitted. -/
theorem straddle {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
    {y Γ : ℕ → ℕ} (D : OddStepData U S P a b y Γ) (h : ℕ) (hh : 2 ≤ h) (he : h % 2 = 0)
    (hlo : h * a + 2 * (b - a) - 4 * P (67 / 220 - a) < 1)
    (hhi : 1 < h * a + (h - 2) * (b - a) + 4 * P (67 / 220 - a)) : False := by
  have hl := D.profile.le_atTop
  obtain ⟨n, hlon, hhin, hlev, h420, hnS, hn0⟩ := ((D.ends h).1.eventually (gt_mem_nhds hlo) |>.and
    <| (D.ends h).2.eventually (lt_mem_nhds hhi) |>.and <| D.lev h hh |>.and <| D.even |>.and
    <| D.profile.omits |>.and <| hl (eventually_gt_atTop 0)).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [div_lt_iff₀ hn', one_mul] at hlon
  rw [← sub_div, lt_div_iff₀ hn', one_mul] at hhin
  exact hnS (hlev n (by omega) (by exact_mod_cast hlon.le) (by
    have : ((n + 2 * Γ n : ℕ) : ℝ) ≤ ((h * y n : ℕ) : ℝ) := by push_cast at hhin ⊢; linarith
    exact_mod_cast this))

open Erdos361.Certificates Erdos361.Certificates.TwoOddStep in
/-- **The odd step.** The brackets `Z_6 ≤ 1 ≤ L_8` confine the scales of `x_n` and of the largest
short-prefix member to `[545, 612]/4400 × [720, 740]/4400`, which nine checked rectangles and the
bound `a + b ≤ c` cover. -/
theorem twoOddStep : TwoOddStep := by
  intro U S P a b y Γ hP h420 ha ha' hmix hb1 hb2 hb3 hy hshort hlev hends
  by_contra hH
  push Not at hH
  have D : OddStepData U S P a b y Γ := ⟨hP, h420, hy, hshort, hlev, hends, by linarith⟩
  have hx := D.excess
  -- `L_6 < 1`, so `Z_6 ≤ 1`; `Z_8 > 1`, so `L_8 ≥ 1`.
  have hZ6 : (6 : ℝ) * a + (6 - 2) * (b - a) + 4 * P (67 / 220 - a) ≤ 1 := by
    by_contra h
    exact straddle D 6 (by norm_num) (by norm_num) (by push_cast; linarith)
      (by push_cast; linarith)
  have hL8 : 1 ≤ (8 : ℝ) * a + 2 * (b - a) - 4 * P (67 / 220 - a) := by
    by_contra h
    exact straddle D 8 (by norm_num) (by norm_num) (by push_cast; linarith)
      (by push_cast; linarith)
  have hcov (R : Rect) (segs : List Seg) (hok : segsOK R segs = true) (l r bl bt : ℚ)
      (hR : R.l.val = l ∧ R.r.val = r ∧ R.b.val = bl ∧ R.t.val = bt) (h₁ : (l : ℝ) ≤ a)
      (h₂ : a ≤ (r : ℝ)) (h₃ : (bl : ℝ) ≤ b) (h₄ : b ≤ (bt : ℝ)) : False := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR
    linarith [rect_bound D (by linarith) R segs hok h₂ h₁ h₃ h₄]
  have hR (R : Rect) (l r bl bt : ℚ) (h₁ : (R.l.num : ℚ) / (R.l.denPred + 1) = l)
      (h₂ : (R.r.num : ℚ) / (R.r.denPred + 1) = r) (h₃ : (R.b.num : ℚ) / (R.b.denPred + 1) = bl)
      (h₄ : (R.t.num : ℚ) / (R.t.denPred + 1) = bt) :
      R.l.val = l ∧ R.r.val = r ∧ R.b.val = bl ∧ R.t.val = bt := by
    simp only [NQ.val, NQ.den, Nat.cast_succ]
    exact ⟨h₁, h₂, h₃, h₄⟩
  -- Split `a` at `578, 595, 603, 607, 609` and `b` at `730, 732, 735` (units of `1/4400`).
  rcases le_total a (578 / 4400) with h1 | h1
  · exact hcov rect0 segs0 segs0_ok (545 / 4400) (578 / 4400) (720 / 4400) (740 / 4400)
      (hR rect0 _ _ _ _ (by norm_num [rect0]) (by norm_num [rect0]) (by norm_num [rect0])
        (by norm_num [rect0])) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total a (595 / 4400) with h2 | h2
  · exact hcov rect1 segs1 segs1_ok (578 / 4400) (595 / 4400) (720 / 4400) (740 / 4400)
      (hR rect1 _ _ _ _ (by norm_num [rect1]) (by norm_num [rect1]) (by norm_num [rect1])
        (by norm_num [rect1])) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total a (603 / 4400) with h3 | h3
  · rcases le_total b (730 / 4400) with h4 | h4
    · exact hcov rect2 segs2 segs2_ok (595 / 4400) (603 / 4400) (720 / 4400) (730 / 4400)
        (hR rect2 _ _ _ _ (by norm_num [rect2]) (by norm_num [rect2]) (by norm_num [rect2])
          (by norm_num [rect2])) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    · exact hcov rect4 segs4 segs4_ok (595 / 4400) (603 / 4400) (730 / 4400) (740 / 4400)
        (hR rect4 _ _ _ _ (by norm_num [rect4]) (by norm_num [rect4]) (by norm_num [rect4])
          (by norm_num [rect4])) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total b (730 / 4400) with h4 | h4
  · exact hcov rect3 segs3 segs3_ok (603 / 4400) (612 / 4400) (720 / 4400) (730 / 4400)
      (hR rect3 _ _ _ _ (by norm_num [rect3]) (by norm_num [rect3]) (by norm_num [rect3])
        (by norm_num [rect3])) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total b (735 / 4400) with h5 | h5
  · rcases le_total a (607 / 4400) with h6 | h6
    · exact hcov rect5 segs5 segs5_ok (603 / 4400) (607 / 4400) (730 / 4400) (735 / 4400)
        (hR rect5 _ _ _ _ (by norm_num [rect5]) (by norm_num [rect5]) (by norm_num [rect5])
          (by norm_num [rect5])) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    rcases le_total a (609 / 4400) with h7 | h7
    · exact hcov rect6 segs6 segs6_ok (607 / 4400) (609 / 4400) (730 / 4400) (735 / 4400)
        (hR rect6 _ _ _ _ (by norm_num [rect6]) (by norm_num [rect6]) (by norm_num [rect6])
          (by norm_num [rect6])) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    rcases le_total b (732 / 4400) with h8 | h8
    · exact hcov rect7 segs7 segs7_ok (609 / 4400) (612 / 4400) (730 / 4400) (732 / 4400)
        (hR rect7 _ _ _ _ (by norm_num [rect7]) (by norm_num [rect7]) (by norm_num [rect7])
          (by norm_num [rect7])) (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith)
    -- `a + b ≤ c` discards `[609, 612] × [732, 735]`.
    linarith
  rcases le_total a (607 / 4400) with h6 | h6
  · exact hcov rect8 segs8 segs8_ok (603 / 4400) (607 / 4400) (735 / 4400) (740 / 4400)
      (hR rect8 _ _ _ _ (by norm_num [rect8]) (by norm_num [rect8]) (by norm_num [rect8])
        (by norm_num [rect8])) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  -- `a + b ≤ c` discards `[607, 612] × [735, 740]`.
  linarith

/-- **Anchor A1 at `6/55 ≤ a ≤ 153/1100`** (A1.2). -/
theorem two : ScaledPrefixBound 420 (67 / 220) (3 / 55) (6 / 55) (153 / 1100) :=
  two_of_oddStep twoOddStep

end Erdos361.A1
