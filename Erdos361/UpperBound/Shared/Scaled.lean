module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Prefix bounds restricted to a range of minimum scales

Many row bounds rest on anchors that hold on a class of targets only for submonoids whose least
positive member has scale in a given range. `ScaledPrefixBound d s v aLo aHi` states such a
bound. A failure of it carries, along an ultrafilter, a standing profile with a fixed excess
over `v` and its scale in `[aLo, aHi]`. Conversely the bound bounds the profile of every family
on the class with its scale in the range. Bounds on windows covering a range of scales combine
to a bound on the range, and on the full range `[0, s]` the bound is the row bound
`MiddleThreshold`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

/-- **Fixed-excess extraction.** If a scale-restricted prefix bound fails, some ultrafilter on
targets divisible by `d` carries a standing profile whose scale lies in `[aLo, aHi]` and whose
prefix counts at `s` exceed `v` by a fixed `ε > 0` at every target, and so in the limit. -/
theorem exists_standingProfile_of_not_scaledPrefixBound {d : ℕ} {s v aLo aHi : ℝ}
    (h : ¬ ScaledPrefixBound d s v aLo aHi) :
    ∃ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a ε : ℝ), 0 < ε ∧
      StandingProfile U S P a ∧ 0 ≤ a ∧ aLo ≤ a ∧ a ≤ aHi ∧ v + ε ≤ P s ∧
      ∀ᶠ n in U, d ∣ n ∧ 0 < leastPositive (S n) ∧
        (v + ε) * n < semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
  classical
  unfold ScaledPrefixBound at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  -- A submonoid at the target `n` violates the bound with margin `1 / (k + 1)`.
  let good (k n : ℕ) (S : AddSubmonoid ℕ) : Prop :=
    n ∉ S ∧ 0 < leastPositive S ∧ (aLo - 1 / (k + 1)) * n ≤ leastPositive S ∧
      (leastPositive S : ℝ) ≤ (aHi + 1 / (k + 1)) * n ∧
      (v + ε) * n < semigroupPrefixCard S ⌊s * n⌋₊
  let bad (k n : ℕ) : Prop := k ≤ n ∧ d ∣ n ∧ ∃ S, good k n S
  have hanti {k k' n : ℕ} (hkk' : k ≤ k') (h : bad k' n) : bad k n := by
    obtain ⟨hk'n, hd, S, hnS, hpos, hlo, hhi, hlarge⟩ := h
    have hδ : (1 : ℝ) / (k' + 1) ≤ 1 / (k + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hkk')
    have hn := Nat.cast_nonneg (α := ℝ) n
    refine ⟨hkk'.trans hk'n, hd, S, hnS, hpos, le_trans ?_ hlo, hhi.trans ?_, hlarge⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) hn
    · exact mul_le_mul_of_nonneg_right (by linarith) hn
  -- The bad targets of each margin form a decreasing family of nonempty sets.
  have hne (k : ℕ) : NeBot (𝓟 {n | bad k n}) := by
    obtain ⟨n, hn, hd, S, hS⟩ := hbad (1 / (k + 1)) (by positivity) k
    exact principal_neBot_iff.mpr ⟨n, hn, hd, S, hS⟩
  have : NeBot (⨅ k, 𝓟 {n | bad k n}) :=
    iInf_neBot_of_directed (directed_of_isDirected_le fun i j hij =>
      principal_mono.mpr fun n hn => hanti hij hn) hne
  let U := Ultrafilter.of (⨅ k, 𝓟 {n | bad k n})
  have hbadU (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), bad k n :=
    (Ultrafilter.of_le _).trans (iInf_le _ k) (mem_principal_self _)
  have hUtop : (U : Filter ℕ) ≤ atTop := fun t ht => by
    obtain ⟨N, hN⟩ := mem_atTop_sets.mp ht
    exact Filter.mem_of_superset (hbadU N) fun n hn => hN n hn.1
  -- At each target take the best margin available.
  let K (n : ℕ) : ℕ := Nat.findGreatest (fun k => bad k n) n
  have hK (n : ℕ) (h0 : bad 0 n) : bad (K n) n :=
    Nat.findGreatest_spec (P := fun k => bad k n) (Nat.zero_le n) h0
  have hchoose (n : ℕ) : ∃ S, bad 0 n → good (K n) n S := by
    by_cases h0 : bad 0 n
    · obtain ⟨-, -, S, hS⟩ := hK n h0
      exact ⟨S, fun _ => hS⟩
    · exact ⟨⊥, fun h => absurd h h0⟩
  choose S hS using hchoose
  have hgood (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), d ∣ n ∧ good (K n) n (S n) ∧ k ≤ K n := by
    filter_upwards [hbadU 0, hbadU k] with n h0 hk
    exact ⟨h0.2.1, hS n h0, Nat.le_findGreatest hk.1 hk⟩
  have hpos : ∀ᶠ n in (U : Filter ℕ), 0 < n := hUtop (eventually_gt_atTop 0)
  -- Along `U` the scales lie within `1 / (k + 1)` of `[aLo, aHi]` for every `k`.
  have hwindow (k : ℕ) : ∀ᶠ n in (U : Filter ℕ),
      aLo - 1 / (k + 1) ≤ (leastPositive (S n) : ℝ) / n ∧
        (leastPositive (S n) : ℝ) / n ≤ aHi + 1 / (k + 1) := by
    filter_upwards [hgood k, hpos] with n hgk hn
    obtain ⟨-, ⟨-, -, hlo, hhi, -⟩, hk⟩ := hgk
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hδ : (1 : ℝ) / (K n + 1) ≤ 1 / (k + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
    rw [le_div_iff₀ hn', div_le_iff₀ hn']
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hn'.le) hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hn'.le)
  obtain ⟨P, hP⟩ := exists_isProfile U hUtop S
  obtain ⟨a, ha0, -, ha⟩ := boundedTendsto U (fun n => (leastPositive (S n) : ℝ) / n) 0 (aHi + 1)
    (by
      filter_upwards [hwindow 0] with n hn
      refine ⟨by positivity, ?_⟩
      simpa using hn.2)
  have haLo : aLo ≤ a := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := ge_of_tendsto ha ((hwindow k).mono fun _ h => h.1)
    linarith
  have haHi : a ≤ aHi := by
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := le_of_tendsto ha ((hwindow k).mono fun _ h => h.2)
    linarith
  have hexcess : ∀ᶠ n in (U : Filter ℕ), d ∣ n ∧ 0 < leastPositive (S n) ∧
      (v + ε) * n < semigroupPrefixCard (S n) ⌊s * n⌋₊ := by
    filter_upwards [hgood 0] with n hg0
    obtain ⟨hd, ⟨-, hlp, -, -, hlarge⟩, -⟩ := hg0
    exact ⟨hd, hlp, hlarge⟩
  have hPs : v + ε ≤ P s := by
    refine ge_of_tendsto (hP.tendsto s) ?_
    filter_upwards [hexcess, hpos] with n hex hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [prefixDensity, le_div_iff₀ hn']
    exact hex.2.2.le
  refine ⟨U, S, P, a, ε, hε, ⟨hP, ?_, ha⟩, ha0, haLo, haHi, hPs, hexcess⟩
  filter_upwards [hgood 0] with n hg0
  exact hg0.2.1.1

/-- **Profile criterion.** A scale-restricted prefix bound holds once no standing profile on the
class, with its scale in the range, has mass above `v` at `s`. -/
theorem scaledPrefixBound_of_profiles {d : ℕ} {s v aLo aHi : ℝ}
    (H : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, d ∣ n ∧ 0 < leastPositive (S n)) →
      0 ≤ a → aLo ≤ a → a ≤ aHi → v < P s → False) :
    ScaledPrefixBound d s v aLo aHi := by
  by_contra h
  obtain ⟨U, S, P, a, ε, hε, hP, ha0, haLo, haHi, hPs, hS⟩ :=
    exists_standingProfile_of_not_scaledPrefixBound h
  exact H U S P a hP (hS.mono fun _ h => ⟨h.1, h.2.1⟩) ha0 haLo haHi (by linarith)

/-- **Anchors along profiles.** A scale-restricted prefix bound bounds the profile at `s` of
every standing family on the class whose scale lies in the range. -/
theorem _root_.Erdos361.ScaledPrefixBound.profile_le {d : ℕ} {s v aLo aHi : ℝ}
    (h : ScaledPrefixBound d s v aLo aHi) {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile l S P a)
    (hS : ∀ᶠ n in l, d ∣ n ∧ 0 < leastPositive (S n)) (haLo : aLo ≤ a) (haHi : a ≤ aHi) :
    P s ≤ v := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  refine le_of_tendsto (hP.tendsto s) ?_
  filter_upwards [hS, hP.omits, hP.scale.eventually (lt_mem_nhds (by linarith : a - δ < a)),
    hP.scale.eventually (gt_mem_nhds (by linarith : a < a + δ)),
    hP.le_atTop (eventually_ge_atTop (max N 1))] with n hn hnS hlo hhi hNn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi
  have hcard := hN n (le_of_max_le_left hNn) hn.1 (S n) hnS hn.2
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) hn'.le) hlo.le)
    (hhi.le.trans (mul_le_mul_of_nonneg_right (by linarith) hn'.le))
  rw [prefixDensity, div_le_iff₀ hn']
  exact hcard

/-- **Combining windows.** If every scale of `[aLo, aHi]` lies in a window carrying the bound,
the bound holds on `[aLo, aHi]`. The margin `δ` makes each window open, so finitely many
windows suffice, and the profile criterion does the covering. -/
theorem _root_.Erdos361.ScaledPrefixBound.of_cover {d : ℕ} {s v aLo aHi : ℝ}
    (h : ∀ a, aLo ≤ a → a ≤ aHi → ∃ b c, b ≤ a ∧ a ≤ c ∧ ScaledPrefixBound d s v b c) :
    ScaledPrefixBound d s v aLo aHi :=
  scaledPrefixBound_of_profiles fun _ _ _ a hP hS _ haLo haHi hlt => by
    obtain ⟨b, c, hb, hc, hbc⟩ := h a haLo haHi
    exact absurd (hbc.profile_le hP hS hb hc) (not_le.mpr hlt)

/-- **Rows.** A scale-restricted prefix bound whose range contains every scale up to `s` is a
row bound on multiples of `d`. -/
theorem _root_.Erdos361.ScaledPrefixBound.middleThreshold {d : ℕ} {s v aLo aHi : ℝ}
    (h : ScaledPrefixBound d s v aLo aHi) (haLo : aLo ≤ 0) (haHi : s ≤ aHi) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hv : 0 ≤ v) : MiddleThreshold d s v :=
  middleThresholdOfProfiles d s v hs0 hs1 hv fun _ _ _ _ hP hS ha0 has hlt =>
    absurd (h.profile_le hP (hS.mono fun _ h => ⟨h.1, h.2.1⟩) (haLo.trans ha0) (has.trans haHi))
      (not_le.mpr hlt)

/-- A row bound holds at every range of scales. -/
theorem _root_.Erdos361.MiddleThreshold.scaledPrefixBound {d : ℕ} {s v : ℝ}
    (h : MiddleThreshold d s v) (aLo aHi : ℝ) : ScaledPrefixBound d s v aLo aHi := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨1, one_pos, max N 1, fun n hn hd S hnS _ _ _ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrep : semigroupPrefixCard S ⌊s * n⌋₊ ≤ repetitionMaximum ⌊s * n⌋₊ n :=
    (repetitionMaximum_le_iff_semigroupPrefixCard_le _ _ _).mp le_rfl S hnS
  have hmax : (repetitionMaximum ⌊s * n⌋₊ n : ℝ) ≤ maximumSizeReal s n := by
    exact_mod_cast repetitionMaximum_le_intervalMaximumSize ⌊s * n⌋₊ n
  have hbound := hN n (le_of_max_le_left hn) hd
  rw [div_le_iff₀ hn'] at hbound
  exact ((Nat.cast_le.mpr hrep).trans hmax).trans hbound

/-- A bound on multiples of `d` holds on multiples of any multiple of `d`. -/
theorem _root_.Erdos361.ScaledPrefixBound.restrict {d g : ℕ} {s v aLo aHi : ℝ}
    (h : ScaledPrefixBound d s v aLo aHi) (hdg : d ∣ g) : ScaledPrefixBound g s v aLo aHi := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  exact ⟨δ, hδ, N, fun n hn hg => hN n hn (hdg.trans hg)⟩

/-- A bound survives a larger value and a smaller range of scales. -/
theorem _root_.Erdos361.ScaledPrefixBound.mono {d : ℕ} {s v v' aLo aHi aLo' aHi' : ℝ}
    (h : ScaledPrefixBound d s v aLo aHi) (hv : v ≤ v') (hLo : aLo ≤ aLo') (hHi : aHi' ≤ aHi) :
    ScaledPrefixBound d s v' aLo' aHi' := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  refine ⟨δ, hδ, N, fun n hn hd S hnS hpos hlo hhi => ?_⟩
  have hn' := Nat.cast_nonneg (α := ℝ) n
  have hcard := hN n hn hd S hnS hpos
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) hn') hlo)
    (hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hn'))
  exact hcard.trans (mul_le_mul_of_nonneg_right (by linarith) hn')

end Erdos361.Shared
