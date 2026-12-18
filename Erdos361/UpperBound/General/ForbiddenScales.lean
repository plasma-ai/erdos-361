module

public import Erdos361.UpperBound.General.RayPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Forbidden scales

The profile bound rules out members at the normalized scales of explicit open intervals. Each
family supposes a member sequence with limit `ζ` inside the interval and derives `P s ≤ B` from
the paired prefix bound (P) and the shell pairing, which contradicts the excess `B < P s`. Along
an ultrafilter the absence of such sequences makes the interval forbidden in the sense of
`ForbiddenInterval`.

* (P): with a pair cap at a period of scale `Y`, the `K` windows down from `T` pair off, so
  `P T ≤ K Y / 4` once the bottom of the last window is at most the scale `a`.
* Family 2: (P) at the least positive member up to `T ≤ s`, and the shell `(T, s]` reflected in
  the omitted target `n - z`.
* Family 3: the member sequence is itself an actual period of scale `ζ`; (P) with it up to `s`,
  or up to `T = (1 + (2K - 1) ζ) / 4 < s` with the shell reflected in `n - j z - p x`.
* Pullbacks: `h z + j x` is a member whenever `z` is.
-/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

/-- **Inclusion.** A subinterval of a forbidden interval is forbidden. -/
theorem ForbiddenInterval.mono {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {L R L' R' : ℝ}
    (hF : ForbiddenInterval l S L R) (hL : L ≤ L') (hR : R' ≤ R) :
    ForbiddenInterval l S L' R' :=
  fun c c' hc hc' => hF c c' (by linarith) (by linarith)

/-- **Compact witness.** Along an ultrafilter of large targets, an interval of scales is
forbidden once no eventual member sequence has its normalized limit inside it. -/
theorem forbiddenInterval_of_limits {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {L R : ℝ}
    (hU : (U : Filter ℕ) ≤ atTop)
    (h : ∀ (z : ℕ → ℕ) (ζ : ℝ), L < ζ → ζ < R → (∀ᶠ n in U, z n ∈ S n) →
      Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ) → False) :
    ForbiddenInterval U S L R := by
  intro c c' hc hc'
  by_contra hev
  rw [← Ultrafilter.eventually_not] at hev
  have hpick (n : ℕ) : ∃ z : ℕ, (∃ w ∈ S n, c * n ≤ (w : ℝ) ∧ (w : ℝ) ≤ c' * n) →
      z ∈ S n ∧ c * n ≤ (z : ℝ) ∧ (z : ℝ) ≤ c' * n := by
    by_cases hw : ∃ w ∈ S n, c * n ≤ (w : ℝ) ∧ (w : ℝ) ≤ c' * n
    · obtain ⟨w, hw⟩ := hw
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' hw⟩
  choose z hz using hpick
  have hz' : ∀ᶠ n in U, z n ∈ S n ∧ c * n ≤ (z n : ℝ) ∧ (z n : ℝ) ≤ c' * n := by
    filter_upwards [hev] with n hn
    simp only [not_forall, not_not, exists_prop] at hn
    exact hz n hn
  obtain ⟨ζ, hζ₁, hζ₂, hζ⟩ := boundedTendsto U (fun n => (z n : ℝ) / n) c c' (by
    filter_upwards [hz', hU (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ⟨(le_div_iff₀ hn').mpr hn.2.1, (div_le_iff₀ hn').mpr hn.2.2⟩)
  exact h z ζ (by linarith) (by linarith) (hz'.mono fun n hn => hn.1) hζ

/-- **Paired prefix.** With a pair cap at a period of scale `Y ≥ 0`, the `K` windows of length
`Y` down from `T` pair off once their bottom is at most the scale `a`: `P T ≤ K Y / 4`. -/
theorem pairedPrefix {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile l S P a) {Y : ℝ} (hY : 0 ≤ Y) (hcap : WindowPairCap P Y) {K : ℕ}
    {T : ℝ} (hT : 2 * T ≤ 1 + Y) (hbot : T - K * Y ≤ a) (hbudget : 4 * T - 1 ≤ (2 * K - 1) * Y) :
    P T ≤ K * Y / 4 := by
  have h := reverseWindows hP.toIsProfile hY hcap T K hT hbudget
  rwa [sum_windowMass_range, profileZeroBelowScale l S P a hP.toIsProfile hP.scale _ hbot,
    sub_zero] at h

/-- The normalized limit of the signed target `n - j z n - p x n`. -/
private theorem tendsto_signedTarget {l : Filter ℕ} (hl : l ≤ atTop) {z x : ℕ → ℕ}
    {ζ a : ℝ} (hz : Tendsto (fun n => (z n : ℝ) / n) l (𝓝 ζ))
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) (j p : ℕ) :
    Tendsto (fun n : ℕ => (((n : ℤ) - ((j * z n + p * x n : ℕ) : ℤ) : ℤ) : ℝ) / n) l
      (𝓝 (2 * ((1 - j * ζ - p * a) / 2))) := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) l (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  rw [show 2 * ((1 - j * ζ - p * a) / 2) = 1 - j * ζ - p * a by ring]
  refine ((hone.sub (hz.const_mul (j : ℝ))).sub (hx.const_mul (p : ℝ))).congr fun n => ?_
  push_cast
  ring

/-- The shell bound about the omitted signed target `n - j z n - p x n`, for members `z n` and
`x n`. -/
private theorem shell_signedTarget {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} (hP : IsProfile l S P) (homits : ∀ᶠ n in l, n ∉ S n) {z x : ℕ → ℕ}
    {ζ a : ℝ} (hzS : ∀ᶠ n in l, z n ∈ S n) (hxS : ∀ᶠ n in l, x n ∈ S n)
    (hz : Tendsto (fun n => (z n : ℝ) / n) l (𝓝 ζ))
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) (j p : ℕ) {T s : ℝ} (hT : 0 ≤ T)
    (hTs : T ≤ s) :
    P s - P T ≤ max ((1 - j * ζ - p * a) / 2 - T) (s - (1 - j * ζ - p * a) / 2) := by
  have homit : ∀ᶠ n in l, ¬ MemInt (S n) ((n : ℤ) - ((j * z n + p * x n : ℕ) : ℤ)) := by
    filter_upwards [homits, hzS, hxS] with n hn hzn hxn
    have hjz : j * z n ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hzn j
    have hpx : p * x n ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hxn p
    exact not_memInt_sub hn ((S n).add_mem hjz hpx)
  exact reflectedShell hP hT hTs fun α β hα hαβ =>
    pairCountOmittedLimit hP homit (tendsto_signedTarget hP.le_atTop hz hx j p) hα hαβ

/-- **Family 2.** Let `δ = B - K a / 4` and let `0 ≤ T ≤ s` satisfy the gates of (P) at the
least positive member. A member at a scale in `(1 - 2T - 2δ, 1 - 2s + 2δ)` would put the
reflection center of the shell `(T, s]` within `δ` of both ends, giving `P s < P T + δ ≤ B`. -/
theorem forbidden_family2 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hcap : WindowPairCap P a)
    (hB : B < P s) {K : ℕ} {T : ℝ} (hT₀ : 0 ≤ T) (hTs : T ≤ s) (hT₁ : 2 * T ≤ 1 + a)
    (hT₂ : T ≤ (K + 1) * a) (hT₃ : 4 * T - 1 ≤ (2 * K - 1) * a) :
    ForbiddenInterval U S (1 - 2 * T - 2 * (B - K * a / 4)) (1 - 2 * s + 2 * (B - K * a / 4)) := by
  have hPT := pairedPrefix hP ha.le hcap hT₁ (by linarith) hT₃
  have hx := leastPositive_actualPeriod hP ha
  refine forbiddenInterval_of_limits hP.le_atTop fun z ζ h₁ h₂ hz hlim => ?_
  have hsh := shell_signedTarget hP.toIsProfile hP.omits hz hx.mem hlim hx.tendsto 1 0 hT₀ hTs
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at hsh
  have hmax : max ((1 - ζ) / 2 - T) (s - (1 - ζ) / 2) < B - K * a / 4 :=
    max_lt (by linarith) (by linarith)
  linarith

/-- **Family 3 with `T = s`.** A member sequence at a scale `ζ > 0` is an actual period. With
the pair cap at every actual period and the gates of (P) up to `s` at scale `ζ`, it would give
`P s ≤ K ζ / 4 ≤ B`. -/
theorem forbidden_family3s {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a)
    (hcap : ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y → WindowPairCap P Y) (hB : B < P s)
    {K : ℕ} {L R : ℝ} (hL : 0 ≤ L)
    (hgate : ∀ ζ, L < ζ → ζ < R → 2 * s ≤ 1 + ζ ∧ s - K * ζ ≤ a ∧
      4 * s - 1 ≤ (2 * K - 1) * ζ ∧ K * ζ / 4 ≤ B) :
    ForbiddenInterval U S L R := by
  refine forbiddenInterval_of_limits hP.le_atTop fun z ζ h₁ h₂ hz hlim => ?_
  have hper : IsActualPeriod U S z ζ := ⟨hz, hlim, by linarith⟩
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hgate ζ h₁ h₂
  have := pairedPrefix hP (by linarith) (hcap z ζ hper) g₁ g₂ g₃
  linarith

/-- **Family 3 with `T < s`.** A member sequence at a scale `ζ > 0` is an actual period; (P)
bounds `P T ≤ K ζ / 4` at `T = (1 + (2K - 1) ζ) / 4`, and the shell `(T, s]` reflected in
`n - j z - p x` adds at most the larger distance from its center `(1 - j ζ - p a) / 2`. The
gates make both totals at most `B`. -/
theorem forbidden_family3t {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y → WindowPairCap P Y) (hB : B < P s)
    {K j p : ℕ} {L R : ℝ} (hL : 0 ≤ L)
    (hgate : ∀ ζ, L < ζ → ζ < R →
      0 ≤ 1 + (2 * K - 1) * ζ ∧ (1 + (2 * K - 1) * ζ) / 4 ≤ s ∧
      (1 + (2 * K - 1) * ζ) / 2 ≤ 1 + ζ ∧ (1 + (2 * K - 1) * ζ) / 4 - K * ζ ≤ a ∧
      K * ζ / 4 + ((1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4) ≤ B ∧
      K * ζ / 4 + (s - (1 - j * ζ - p * a) / 2) ≤ B) :
    ForbiddenInterval U S L R := by
  have hx := leastPositive_actualPeriod hP ha
  refine forbiddenInterval_of_limits hP.le_atTop fun z ζ h₁ h₂ hz hlim => ?_
  have hper : IsActualPeriod U S z ζ := ⟨hz, hlim, by linarith⟩
  obtain ⟨g₀, g₁, g₂, g₃, g₄, g₅⟩ := hgate ζ h₁ h₂
  have hPT := pairedPrefix hP (by linarith) (hcap z ζ hper) (T := (1 + (2 * K - 1) * ζ) / 4)
    (by linarith) g₃ (by linarith)
  have hsh := shell_signedTarget hP.toIsProfile hP.omits hz hx.mem hlim hx.tendsto j p
    (by linarith) g₁
  have hmax := max_le (a := (1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4)
    (b := s - (1 - j * ζ - p * a) / 2) (c := B - K * ζ / 4) (by linarith) (by linarith)
  linarith

/-- **Pullback.** Members `z` give members `h z + j x` for an actual period `x` of scale `a`, so
a forbidden interval `(L, R)` forbids `((L - j a) / h, (R - j a) / h)`. -/
theorem ForbiddenInterval.pullback {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {x : ℕ → ℕ}
    {a : ℝ} (hl : l ≤ atTop) (hxS : ∀ᶠ n in l, x n ∈ S n)
    (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) {L R : ℝ}
    (hF : ForbiddenInterval l S L R) {h : ℕ} (hh : 1 ≤ h) (j : ℕ) :
    ForbiddenInterval l S ((L - j * a) / h) ((R - j * a) / h) := by
  intro c c' hc hc'
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [div_lt_iff₀ hh'] at hc
  rw [lt_div_iff₀ hh'] at hc'
  set g := min (c * h - (L - j * a)) ((R - j * a) - c' * h) with hg
  have hg₀ : 0 < g := lt_min (by linarith) (by linarith)
  set ε := g / (2 * (j + 1)) with hε
  have hε₀ : 0 < ε := by positivity
  have hjε : j * ε ≤ g / 2 := by
    rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hg₁ : g ≤ c * h - (L - j * a) := min_le_left _ _
  have hg₂ : g ≤ (R - j * a) - c' * h := min_le_right _ _
  filter_upwards [hF (h * c + j * (a - ε)) (h * c' + j * (a + ε)) (by nlinarith)
      (by nlinarith), hxS, Metric.tendsto_nhds.mp hx ε hε₀, hl (eventually_gt_atTop 0)]
    with n hn hxn hxa hn0
  intro z hz ⟨hz₁, hz₂⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.dist_eq, abs_lt] at hxa
  obtain ⟨hxa₁, hxa₂⟩ := hxa
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hn'] at hxa₁
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hn'] at hxa₂
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hhz : h * z ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hz h
  have hjx : j * x n ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hxn j
  apply hn (h * z + j * x n) ((S n).add_mem hhz hjx)
  push_cast
  constructor <;> nlinarith

/-! ## Pointwise exclusion

The family arguments exclude one limiting scale at a time. Family 3 also excludes the ends of
its interval, where its gates still hold, so touching family-3 intervals can be joined. -/

/-- No eventual member sequence has the normalized limit `ζ`. -/
def LimitFree (l : Filter ℕ) (S : ℕ → AddSubmonoid ℕ) (ζ : ℝ) : Prop :=
  ∀ z : ℕ → ℕ, (∀ᶠ n in l, z n ∈ S n) → Tendsto (fun n => (z n : ℝ) / n) l (𝓝 ζ) → False

/-- Along an ultrafilter of large targets, an interval of excluded limits is forbidden. -/
theorem forbiddenInterval_of_limitFree {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {L R : ℝ} (hU : (U : Filter ℕ) ≤ atTop) (h : ∀ ζ, L < ζ → ζ < R → LimitFree U S ζ) :
    ForbiddenInterval U S L R :=
  forbiddenInterval_of_limits hU fun z ζ h₁ h₂ hz hlim => h ζ h₁ h₂ z hz hlim

/-- **Pointwise.** Family 2 excludes every scale strictly inside its interval. -/
theorem limitFree_family2 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hcap : WindowPairCap P a)
    (hB : B < P s) {K : ℕ} {T : ℝ} (hT₀ : 0 ≤ T) (hTs : T ≤ s) (hT₁ : 2 * T ≤ 1 + a)
    (hT₂ : T ≤ (K + 1) * a) (hT₃ : 4 * T - 1 ≤ (2 * K - 1) * a) {ζ : ℝ}
    (h₁ : 1 - 2 * T - 2 * (B - K * a / 4) < ζ) (h₂ : ζ < 1 - 2 * s + 2 * (B - K * a / 4)) :
    LimitFree U S ζ := by
  intro z hz hlim
  have hPT := pairedPrefix hP ha.le hcap hT₁ (by linarith) hT₃
  have hx := leastPositive_actualPeriod hP ha
  have hsh := shell_signedTarget hP.toIsProfile hP.omits hz hx.mem hlim hx.tendsto 1 0 hT₀ hTs
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at hsh
  have hmax : max ((1 - ζ) / 2 - T) (s - (1 - ζ) / 2) < B - K * a / 4 :=
    max_lt (by linarith) (by linarith)
  linarith

/-- **Pointwise.** Family 3 with `T = s` excludes every positive scale at which its gates hold. -/
theorem limitFree_family3s {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a)
    (hcap : ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y → WindowPairCap P Y) (hB : B < P s)
    {K : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (g₁ : 2 * s ≤ 1 + ζ) (g₂ : s - K * ζ ≤ a)
    (g₃ : 4 * s - 1 ≤ (2 * K - 1) * ζ) (g₄ : K * ζ / 4 ≤ B) : LimitFree U S ζ := by
  intro z hz hlim
  have := pairedPrefix hP hζ.le (hcap z ζ ⟨hz, hlim, hζ⟩) g₁ g₂ g₃
  linarith

/-- **Pointwise.** Family 3 with `T = (1 + (2K - 1) ζ) / 4` excludes every positive scale at
which its gates hold. -/
theorem limitFree_family3t {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y → WindowPairCap P Y) (hB : B < P s)
    {K j p : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (g₀ : 0 ≤ 1 + (2 * K - 1) * ζ)
    (g₁ : (1 + (2 * K - 1) * ζ) / 4 ≤ s) (g₂ : (1 + (2 * K - 1) * ζ) / 2 ≤ 1 + ζ)
    (g₃ : (1 + (2 * K - 1) * ζ) / 4 - K * ζ ≤ a)
    (g₄ : K * ζ / 4 + ((1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4) ≤ B)
    (g₅ : K * ζ / 4 + (s - (1 - j * ζ - p * a) / 2) ≤ B) : LimitFree U S ζ := by
  have hx := leastPositive_actualPeriod hP ha
  intro z hz hlim
  have hPT := pairedPrefix hP hζ.le (hcap z ζ ⟨hz, hlim, hζ⟩)
    (T := (1 + (2 * K - 1) * ζ) / 4) (by linarith) g₃ (by linarith)
  have hsh := shell_signedTarget hP.toIsProfile hP.omits hz hx.mem hlim hx.tendsto j p
    (by linarith) g₁
  have hmax := max_le (a := (1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4)
    (b := s - (1 - j * ζ - p * a) / 2) (c := B - K * ζ / 4) (by linarith) (by linarith)
  linarith

/-- **Pointwise.** If `h ζ + j a` is excluded, so is `ζ`: members `z` give members `h z + j x`. -/
theorem LimitFree.of_pullback {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {x : ℕ → ℕ} {a : ℝ}
    (hxS : ∀ᶠ n in l, x n ∈ S n) (hx : Tendsto (fun n => (x n : ℝ) / n) l (𝓝 a)) (h j : ℕ)
    {ζ : ℝ} (hfree : LimitFree l S (h * ζ + j * a)) : LimitFree l S ζ := by
  intro z hz hlim
  refine hfree (fun n => h * z n + j * x n) ?_ ?_
  · filter_upwards [hz, hxS] with n hzn hxn
    have hhz : h * z n ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hzn h
    have hjx : j * x n ∈ S n := by simpa only [smul_eq_mul] using (S n).nsmul_mem hxn j
    exact (S n).add_mem hhz hjx
  · refine ((hlim.const_mul (h : ℝ)).add (hx.const_mul (j : ℝ))).congr fun n => ?_
    push_cast
    ring

end Erdos361
