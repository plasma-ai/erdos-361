module

public import Erdos361.UpperBound.Outer.Band
public import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.Certificates.LowBandsDense.Band6
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Outer.LowBands.Band6
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Exceptional fibers of band six

At band six the exceptional orders are 8, 11 and 13, and the arity of the shifted sums is
four, since `6t ≤ 1` for `t ≤ 1/6`. At a cutoff `t ≤ 1/6` a half-full fiber leaves at most three
labels at 11 and 13. Three labels are capped through the kernel check of that level by `1/56` at
the cutoff `59/364` and by `1/52` at `1/6`, which bound every smaller cutoff
(`band6_exceptional`). Each is at most the base `max(1/56, s - 1/7)` of the band where it
applies, and two labels are at most the ramp of the prime (`band6_exceptional_le`).

At 8 the targets are 4 modulo 8. The aperiodic quotient of the shifted sums has order 2, 4 or
8, and 2 and 4 divide the target, so it is 8 itself and the row is a support with at most two
labels (`band6_eight_support`). Its nonzero label `c` has `c + c ≠ 0`, or the labels would be a
subgroup. A dense zero label meets the target in two or four copies of `c`, so the masses are at
most `t` when `t ≤ 1/4` (`sum_le_twoLabels_eight`), and the profile is at most `s/8` on the band
(`band6_eight_le`). -/

@[expose] public section

open Filter

namespace Erdos361

open Shared Certificates.LowBandsDense

/-- **Two labels modulo 8.** Masses with the packing rows of labels within `{0, c}` modulo 8,
with `c + c ≠ 0`, and the target 4 are at most `t` when `t ≤ 1/4`: the double of `c` is not a
label, so `c` is sparse, and a dense zero label meets the target in two or four copies of
`c`. -/
theorem sum_le_twoLabels_eight {A : Finset (ZMod 8)} {b c : ZMod 8} {t : ℝ} {μ : ZMod 8 → ℝ}
    (hrows : PackingRows 8 A b t μ) (hA : A ⊆ {0, c}) (hc0 : c ≠ 0) (hcc0 : c + c ≠ 0)
    (hb : b = 4) (ht : t ≤ 1 / 4) : ∑ r, μ r ≤ t := by
  rw [sum_eq_of_twoLabels hrows hA hc0]
  have hμ0 := hrows.le 0
  have hμc := hrows.nonneg c
  by_cases hcA : c ∈ A
  swap
  · rw [hrows.zero_of_notMem c hcA]
    linarith
  -- The double of `c` is not a label, so `c` is sparse.
  have hcc : c + c ∉ A := by
    intro hin
    rcases Finset.mem_insert.mp (hA hin) with h | h
    · exact hcc0 h
    · exact hc0 (by simpa using Finset.mem_singleton.mp h)
  have hcsparse := hrows.closure [c, c] (by simp [hcA]) (by simpa using hcc)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at hcsparse
  push_cast at hcsparse
  by_cases hdense : t < 2 * μ 0
  swap
  · linarith
  -- A dense zero label meets the target in `m` copies of `c`.
  have hrow (m : ℕ) (hm : (m : ZMod 8) * c = b) : 2 * μ 0 + m * μ c + 1 ≤ (m + 2) * t := by
    have := hrows.zero hdense (List.replicate m c) (fun y hy => by
      rw [List.eq_of_mem_replicate hy]
      exact hcA) (by rw [List.sum_replicate, nsmul_eq_mul, hm])
    simpa only [List.map_replicate, List.sum_replicate, List.length_replicate, nsmul_eq_mul]
      using this
  subst hb
  rcases (by decide : ∀ y : ZMod 8, y ≠ 0 → y + y ≠ 0 →
      (2 : ℕ) * y = 4 ∨ (4 : ℕ) * y = 4) c hc0 hcc0 with h | h
  · have := hrow 2 h
    push_cast at this
    linarith
  · have := hrow 4 h
    push_cast at this
    linarith

section Profile

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- **Band-six exceptional fiber at 11 or 13.** At a cutoff `t ≤ T` above the scale, where the
cap `C` is `1/56` at `T = 59/364` and `1/52` at `T = 1/6`, a half-full fiber at a label modulo
`p = 11` or `13`, where `p` divides the least positive members and misses the targets, leaves
at most two labels in the row modulo `p` through `t n`, unless the profile at `t` is at most
`C`. -/
theorem band6_exceptional (hP : StandingProfile U S P a) (hat : a ≤ t) (ht : 0 ≤ t)
    {T C : ℝ} (hTC : T = 59 / 364 ∧ C = 1 / 56 ∨ T = 1 / 6 ∧ C = 1 / 52) (ht' : t ≤ T)
    {p : ℕ} (hp : p = 11 ∨ p = 13) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card) :
    P t ≤ C ∨ ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊t * n⌋₊).card ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hT : T ≤ 1 / 6 := by rcases hTC with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hfib' : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      leastPositive (S n) / p < 2 * (windowFiber (S n) (leastPositive (S n)) p ⌊t * n⌋₊ r).card :=
    hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  have hkt : ((4 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    push_cast
    linarith
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) p ⌊t * n⌋₊
  by_cases htwo : A.card ≤ 2
  · exact Or.inr (hA.mono fun n hn => hn ▸ htwo)
  left
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U ht p
  obtain ⟨n, ⟨-, -, hpn, hcard⟩, hmiss, hcardA, hAn, hbn⟩ :=
    (hfib.and ((eventually_not_wordSum_of_halfFull hP ht hp0 hkt hfib').and
      ((eventually_card_le_of_halfFull hP ht (by norm_num) hkt hfib').and (hA.and hb)))).exists
  rw [hAn] at hmiss hcardA
  -- Kneser leaves three labels at 11 and 13.
  have h3 : A.card = 3 := by rcases hp with rfl | rfl <;> omega
  have h0 : (0 : ZMod p) ∈ A := hAn ▸ zero_mem_rowResidues _ _ _
  have hS : Support p 4 A := ⟨h0, hcardA, aperiodic_of_not_wordSum_prime hmiss⟩
  -- The fiber at `r` is nonempty, so `r` is a label.
  have hrA : r ∈ A :=
    hAn ▸ mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt hcard
      omega)
  have hb' : ∀ᶠ m : ℕ in U, (m : ZMod p) = (n : ZMod p) := hb.mono fun _ h => h.trans hbn.symm
  have hrows := (packingRows_of_profile hP hp0 ht hat (hfib.mono fun _ h => h.2.1) hL hA
    hb').mono h0 ht'
  have hshift := (shiftedRows_of_labelTail hP hp0 ht hL hA hb' (by linarith)
    (halfFull_labelTail hp0 ht hfib')).mono ht' (by linarith : 2 * t ≤ 2 * T)
  have hsum := sum_le_of_shiftedLevelCap (t := T) (cap := C) (fun c hcd hcl _ => by
      obtain rfl : c = 1 := ((Fact.out : p.Prime).eq_one_or_self_of_dvd c hcd).resolve_right
        (by omega)
      rcases hTC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (band6_tripleCap hp).1
      · exact (band6_tripleCap hp).2) hpn hS (by omega) hrA hmiss hrows hshift
  rw [sum_labelMass hP.toIsProfile hL] at hsum
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast hp0)

/-- **Band-six exceptional branch at 11 or 13.** A half-full fiber at the join `9/56` modulo
a missing `p = 11` or `13` dividing the least positive members bounds the profile at every
cutoff `1/7 ≤ s ≤ 1/6` above the scale by the base of the band or by the ramp of `p`. Three
labels give at most `1/56` up to `59/364` and `1/52 = 59/364 - 1/7` above it. -/
theorem band6_exceptional_le (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s)
    (hs : 1 / 7 ≤ s) (hs' : s ≤ 1 / 6) {p : ℕ} (hp : p = 11 ∨ p = 13) {r : ZMod p}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧
      leastPositive (S n) / p <
        2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(9 / 56 : ℝ) * n⌋₊ r).card) :
    P s ≤ bandBase 6 s ∨ P s ≤ primeRampScore p s := by
  have : Fact p.Prime := ⟨by rcases hp with rfl | rfl <;> norm_num⟩
  have hp3 : 3 ≤ p := by omega
  have hramp : 1 / ((p : ℝ) - 1) ≤ s := by
    rcases hp with rfl | rfl <;> norm_num <;> linarith
  have hbase : bandBase 6 s = max (1 / 56) (s - 1 / 7) := by
    unfold bandBase
    norm_num
  have hcases : P s ≤ max (1 / 56) (s - 1 / 7) ∨
      ∀ᶠ n : ℕ in U, (rowResidues (S n) p ⌊s * n⌋₊).card ≤ 2 := by
    rcases le_total s (9 / 56) with hsu | hsu
    · rcases band6_exceptional hP (has.trans hsu) (by norm_num) (T := 59 / 364) (C := 1 / 56)
        (Or.inl ⟨rfl, rfl⟩) (by norm_num) hp hfib with h | h
      · exact Or.inl (((profile_monotone hP.toIsProfile hsu).trans h).trans (le_max_left _ _))
      · exact Or.inr (eventually_card_le_two_mono hsu h)
    rcases le_total s (59 / 364) with hsT | hsT
    · rcases band6_exceptional hP has (by linarith) (T := 59 / 364) (C := 1 / 56)
        (Or.inl ⟨rfl, rfl⟩) hsT hp (eventually_halfFull_mono hsu hfib) with h | h
      · exact Or.inl (h.trans (le_max_left _ _))
      · exact Or.inr h
    · rcases band6_exceptional hP has (by linarith) (T := 1 / 6) (C := 1 / 52)
        (Or.inr ⟨rfl, rfl⟩) hs' hp (eventually_halfFull_mono hsu hfib) with h | h
      · exact Or.inl (h.trans (le_max_of_le_right (by linarith)))
      · exact Or.inr h
  rcases hcases with h | h
  · exact Or.inl (by rw [hbase]; exact h)
  · exact Or.inr (profile_le_primeRampScore hP has hp3 hramp
      ((hfib.and h).mono fun n h => ⟨h.1.2.1, h.1.2.2.1, h.2⟩))

/-- **Support of a half-full fiber at 8.** At a cutoff `t ≤ 1/6`, on targets divisible by 4, a
half-full fiber at a label modulo 8 dividing the least positive members makes the row modulo 8
through `t n` a support of arity four. The sums of four labels miss the target less twice the
label, and their aperiodic quotient has order 2, 4 or 8; 2 and 4 divide the target, so the
quotient is 8 itself. -/
theorem band6_eight_support (hP : StandingProfile U S P a) (ht : 0 ≤ t) (ht' : t ≤ 1 / 6)
    (hn : ∀ᶠ n : ℕ in U, 4 ∣ n) {r : ZMod 8}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 8 ∣ leastPositive (S n) ∧
      leastPositive (S n) / 8 < 2 * (windowFiber (S n) (leastPositive (S n)) 8 ⌊t * n⌋₊ r).card) :
    ∀ᶠ n : ℕ in U, Support 8 4 (rowResidues (S n) 8 ⌊t * n⌋₊) := by
  have hkt : ((4 : ℕ) + 2 : ℝ) * t ≤ 1 := by
    push_cast
    linarith
  filter_upwards [eventually_not_wordSum_of_halfFull hP ht (by norm_num) hkt hfib, hfib, hn]
    with n hmiss hfn h4
  obtain ⟨-, -, hcard⟩ := hfn
  have hr : r ∈ rowResidues (S n) 8 ⌊t * n⌋₊ :=
    mem_rowResidues_of_windowFiber (x := leastPositive (S n)) (by
      have := (Nat.zero_le _).trans_lt hcard
      omega)
  obtain ⟨e, he8, he0, hS, hW⟩ :=
    exists_supportQuotient (by norm_num) (zero_mem_rowResidues _ _ _) hmiss
  rw [image_cast_rowResidues he8] at hS hW
  rw [ZMod.cast_sub he8, ZMod.cast_add he8, ZMod.cast_natCast he8] at hW
  have hcardS := hS.card
  have he : e = 2 ∨ e = 4 ∨ e = 8 := by
    have := Nat.le_of_dvd (by norm_num) he8
    interval_cases e <;> omega
  rcases he with rfl | rfl | rfl
  · -- Order 2 divides the target, so the shifted sums would hit it.
    exfalso
    have hr' : (ZMod.cast r : ZMod 2) ∈ rowResidues (S n) 2 ⌊t * n⌋₊ := by
      rw [← image_cast_rowResidues he8]
      exact Finset.mem_image_of_mem _ hr
    exact hW (wordSum_sub_two_of_dvd (by norm_num) (by norm_num) hr'
      ((by norm_num : 2 ∣ 4).trans h4))
  · -- Order 4 divides the target, so the shifted sums would hit it.
    exfalso
    have hr' : (ZMod.cast r : ZMod 4) ∈ rowResidues (S n) 4 ⌊t * n⌋₊ := by
      rw [← image_cast_rowResidues he8]
      exact Finset.mem_image_of_mem _ hr
    exact hW (wordSum_sub_two_of_dvd (by norm_num) (by norm_num) hr' h4)
  · exact hS

/-- **Band-six exceptional branch at 8.** On targets divisible by 4, a half-full fiber at the
join `9/56` modulo a missing 8 dividing the least positive members bounds the profile at every
cutoff `1/7 ≤ s ≤ 1/6` above the scale by `s/8`. Below the join the row at `s` is inside the
row at the join; above it the fiber stays half full. -/
theorem band6_eight_le (hP : StandingProfile U S P a) {s : ℝ} (has : a ≤ s) (hs : 1 / 7 ≤ s)
    (hs' : s ≤ 1 / 6) (hn : ∀ᶠ n : ℕ in U, 4 ∣ n) {r : ZMod 8}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ 8 ∣ leastPositive (S n) ∧ ¬ 8 ∣ n ∧
      leastPositive (S n) / 8 <
        2 * (windowFiber (S n) (leastPositive (S n)) 8 ⌊(9 / 56 : ℝ) * n⌋₊ r).card) :
    P s ≤ s / 8 := by
  classical
  have hs0 : 0 ≤ s := by linarith
  -- A support at a cutoff `t ≥ s` has a nonzero label `c` with `c + c ≠ 0` whose pair
  -- contains the labels at `s`.
  have hpair (t : ℝ) (hst : s ≤ t)
      (hsupp : ∀ᶠ n : ℕ in U, Support 8 4 (rowResidues (S n) 8 ⌊t * n⌋₊)) :
      ∃ c : ZMod 8, c ≠ 0 ∧ c + c ≠ 0 ∧
        ∀ᶠ n : ℕ in U, rowResidues (S n) 8 ⌊s * n⌋₊ ⊆ {0, c} := by
    obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
      fun n => rowResidues (S n) 8 ⌊t * n⌋₊
    obtain ⟨n, hS, hAn⟩ := (hsupp.and hA).exists
    rw [hAn] at hS
    have hcard : A.card ≤ 2 := by
      have := hS.card
      omega
    obtain ⟨c, hc, hc0, hcc0⟩ : ∃ c : ZMod 8, A ⊆ {0, c} ∧ c ≠ 0 ∧ c + c ≠ 0 := by
      by_cases hex : ∃ c ∈ A, c ≠ 0
      · obtain ⟨c, hcA, hc0⟩ := hex
        have heq : ({0, c} : Finset (ZMod 8)) = A := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hS.zero_mem (Finset.singleton_subset_iff.mpr hcA))
          (by rw [Finset.card_pair (Ne.symm hc0)]; exact hcard)
        exact ⟨c, heq.ge, hc0, fun hcc => hc0 (eq_zero_of_add_self_of_support (by norm_num) hS
          hcard hcA hcc)⟩
      · push Not at hex
        exact ⟨1, fun c hc => by simp [hex c hc], by decide, by decide⟩
    refine ⟨c, hc0, hcc0, hA.mono fun n hn => ?_⟩
    rw [← hn] at hc
    exact (rowResidues_mono (S n) 8 (Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg n)))).trans hc
  obtain ⟨c, hc0, hcc0, hsub⟩ : ∃ c : ZMod 8, c ≠ 0 ∧ c + c ≠ 0 ∧
      ∀ᶠ n : ℕ in U, rowResidues (S n) 8 ⌊s * n⌋₊ ⊆ {0, c} := by
    rcases le_total s (9 / 56) with hsu | hsu
    · exact hpair (9 / 56) hsu (band6_eight_support hP (by norm_num) (by norm_num) hn
        (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩))
    · exact hpair s le_rfl (band6_eight_support hP hs0 hs' hn
        ((eventually_halfFull_mono hsu hfib).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩))
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) 8 ⌊s * n⌋₊
  obtain ⟨b, hb⟩ := eventually_targetLabel U 8
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs0 8
  obtain ⟨n, ⟨-, -, hn8, -⟩, hn4, hsubn, hAn, hbn⟩ :=
    (hfib.and (hn.and (hsub.and (hA.and hb)))).exists
  rw [hAn] at hsubn
  -- The target is 4 modulo 8.
  have hb4 : b = 4 := by
    rw [← hbn, ← ZMod.natCast_mod]
    have : n % 8 = 4 := by omega
    rw [this]
    simp
  have hrows := packingRows_of_profile hP (by norm_num) hs0 has (hfib.mono fun _ h => h.2.1) hL
    hA hb
  have := sum_le_twoLabels_eight hrows hsubn hc0 hcc0 hb4 (by linarith)
  rw [sum_labelMass hP.toIsProfile hL] at this
  push_cast at this
  rw [le_div_iff₀ (by norm_num)]
  linarith

end Profile

end Erdos361
