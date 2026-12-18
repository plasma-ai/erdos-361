module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Rows.T3.Reflect
import Erdos361.UpperBound.Rows.T3.SmallTicket
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Gaps in the members and the top window

A filled `k`-fold interval `(L, R)` of a donor leaves a gap: a member `z` with `h z` reflected
into the interval would put the target in `S`, so no member has scale strictly in
`((1 - R)/h, (1 - L)/h)` (`gap_of_fill`). The profile is constant across a gap
(`profile_eq_of_gap`).

The top window `(t - a, t]` modulo the least positive member `x` holds residues `R` with
`R ∩ (n - m - R) = ∅` when `2t + μ < 1 + a` for a member `m` of scale `μ` (two slots). If an
interval `[α, β]` of the window and its reflection `n - m - k x - [α, β]`, also in the window,
lie in a gap, their residues avoid both `R` and `n - m - R`, so `2 Z_a(t) ≤ a - (β - α)`
(`windowMass_le_of_gap`).

If no member is `3x + o` with `o/n` in a band `[lo, hi]`, a prefix in `[x, y]` pairs off below
the band about a missing sum `2x + o` and has no member `x + o` in it, so its mass is at most
`lo/2` plus its span above `hi` (`profile_le_of_band`). -/

@[expose] public section

open Filter Topology

namespace Erdos361.T3

open Shared

/-- **A gap below a filled interval.** If every integer of class `k ρ` modulo `d` strictly inside
`(L, R)`, with `L ≥ 0`, is eventually a member, and `n - h z` is in that class for every `z`,
then no member `z` has `h z / n` strictly inside `(1 - R, 1 - L)`. -/
theorem gap_of_fill {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a L R : ℝ}
    {d k h : ℕ} {ρ : ZMod d} (hP : StandingProfile U S P a) (hL : 0 ≤ L)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R → ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ →
      lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n)
    (hcls : ∀ᶠ n : ℕ in U, ∀ z : ℕ, (n : ZMod d) = k * ρ + h * z) :
    ∀ lo hi : ℝ, 1 - R < h * lo → h * hi < 1 - L →
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, lo * n ≤ z → (z : ℝ) ≤ hi * n → False := by
  intro lo hi hlo hhi
  filter_upwards [hfill (1 - h * hi) (1 - h * lo) (by linarith) (by linarith), hcls, hP.omits,
    hP.le_atTop (eventually_gt_atTop 0)] with n hn hc hnS hn0
  intro z hz hzlo hzhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h₁ := mul_le_mul_of_nonneg_left hzhi hh
  have h₂ := mul_le_mul_of_nonneg_left hzlo hh
  have h₃ := mul_le_mul_of_nonneg_right (show (h : ℝ) * hi ≤ 1 by linarith) hn'.le
  have hzn : h * z ≤ n := by
    have : (h : ℝ) * z ≤ n := by linarith
    exact_mod_cast this
  have hmem := hn (n - h * z) (by rw [Nat.cast_sub hzn, hc z]; push_cast; ring)
    (by rw [Nat.cast_sub hzn]; push_cast; linarith)
    (by rw [Nat.cast_sub hzn]; push_cast; linarith)
  apply hnS
  have := (S n).add_mem hmem ((S n).nsmul_mem hz h)
  rwa [smul_eq_mul, Nat.sub_add_cancel hzn] at this

/-- **The profile across a gap.** If no member has scale strictly inside `(α, β)`, with
`0 ≤ α ≤ β`, then `P β = P α`. -/
theorem profile_eq_of_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a α β : ℝ}
    (hP : StandingProfile U S P a) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hgap : ∀ lo hi : ℝ, α < lo → hi < β →
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, lo * n ≤ z → (z : ℝ) ≤ hi * n → False) :
    P β = P α := by
  classical
  rcases hαβ.eq_or_lt with rfl | hlt
  · rfl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (profile_monotone hP.toIsProfile hαβ)
  set η := min (ε / 2) ((β - α) / 4) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηε : η ≤ ε / 2 := min_le_left _ _
  have hηβ : η ≤ (β - α) / 4 := min_le_right _ _
  -- No member is counted between the cutoffs `α + η` and `β - η`.
  have heq : P (β - η) = P (α + η) := by
    refine tendsto_nhds_unique (hP.tendsto (β - η)) ((hP.tendsto (α + η)).congr' ?_)
    filter_upwards [hgap (α + η) (β - η) (by linarith) (by linarith),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hfl : ⌊(α + η) * n⌋₊ ≤ ⌊(β - η) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith) hn')
    have hempty : (Finset.Ioc ⌊(α + η) * n⌋₊ ⌊(β - η) * n⌋₊).filter (· ∈ S n) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun z hz hzS => ?_
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hz
      refine hn z hzS ((Nat.lt_floor_add_one _).le.trans ?_) ?_
      · exact_mod_cast (Nat.succ_le_of_lt hz₁ : ⌊(α + η) * n⌋₊ + 1 ≤ z)
      · exact (Nat.cast_le.mpr hz₂).trans (Nat.floor_le
          (mul_nonneg (by linarith) hn'))
    rw [prefixDensity, prefixDensity, semigroupPrefixCard_eq_add (S n) hfl, hempty,
      Finset.card_empty, add_zero]
  have h₁ := profile_sub_le hP.toIsProfile (show β - η ≤ β by linarith)
  have h₂ := profile_sub_le hP.toIsProfile (show α ≤ α + η by linarith)
  linarith

/-- **Two slots with a reflected gap, finite form.** Let `x` and `m` be members, with
`2T + m < n + x` for the target `n ∉ S`, and `R` the residues modulo `x` of the members up to
`T`. If `[lo, hi]` and its reflection `n - (m + k x) - [lo, hi]` lie in the last window
`(T - x, T]` and hold no member, then `R`, its reflection `n - m - R` and the residues of
`[lo, hi]` are disjoint, so `2|R| + (hi + 1 - lo) ≤ x`. -/
theorem card_rowResidues_gap_le {S : AddSubmonoid ℕ} {n x T m k lo hi : ℕ} (hxS : x ∈ S)
    (hx : 0 < x) (hn : n ∉ S) (hmS : m ∈ S) (hbud : 2 * T + m + 1 ≤ n + x)
    (hlo : T < lo + x) (hhi : hi ≤ T) (hkm : m + k * x + hi ≤ n)
    (hlo' : T < n - (m + k * x + hi) + x) (hhi' : n - (m + k * x + lo) ≤ T)
    (hgap : ∀ z, lo ≤ z → z ≤ hi → z ∉ S)
    (hgap' : ∀ z, lo ≤ z → z ≤ hi → n - (m + k * x + z) ∉ S) :
    2 * (rowResidues S x T).card + (hi + 1 - lo) ≤ x := by
  classical
  have : NeZero x := ⟨hx.ne'⟩
  set R := rowResidues S x T with hR
  set c : ZMod x := (n : ZMod x) - m with hc
  set Q := R.image (fun r => c - r) with hQ
  set Z := (Finset.Icc lo hi).image (fun z : ℕ => (z : ZMod x)) with hZ
  have hrep := (projectedPrefixCard S x T hxS hx).2
  -- A residue of `R` held by an integer of the last window is held by a member there.
  have hwin (z : ℕ) (hz : z ∈ lastWindow x T) (hr : (z : ZMod x) ∈ R) : z ∈ S := by
    obtain ⟨z', ⟨hz'W, hz'S, hz'r⟩, -⟩ := hrep _ hr
    rwa [eq_of_mem_lastWindow hz hz'W hz'r.symm]
  have hZW (z : ℕ) (h₁ : lo ≤ z) (h₂ : z ≤ hi) : z ∈ lastWindow x T :=
    mem_lastWindow.mpr ⟨by omega, by omega⟩
  have hRQ : Disjoint R Q := by
    refine Finset.disjoint_left.mpr fun r hr hq => ?_
    obtain ⟨r', hr', hrr'⟩ := Finset.mem_image.mp hq
    have hrr'' : c - r' = r := hrr'
    refine wordOmission S n x 3 ![T, T, m] hn hxS hx (by simp [Fin.sum_univ_three]; omega)
      ((OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨![r, r', (m : ZMod x)], fun i => ?_, ?_⟩)
    · fin_cases i
      · exact hr
      · exact hr'
      · exact natCast_mem_rowResidues hmS le_rfl
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [← hrr'', hc]
      ring
  have hRZ : Disjoint R Z := by
    refine Finset.disjoint_left.mpr fun r hr hz => ?_
    obtain ⟨z, hzI, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hzI
    exact hgap z h₁ h₂ (hwin z (hZW z h₁ h₂) hr)
  have hQZ : Disjoint Q Z := by
    refine Finset.disjoint_left.mpr fun q hq hz => ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨z, hzI, hzq'⟩ := Finset.mem_image.mp hz
    have hzq : (z : ZMod x) = c - r := hzq'
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hzI
    have hwz : m + k * x + z ≤ n := by omega
    apply hgap' z h₁ h₂
    refine hwin _ (mem_lastWindow.mpr ⟨by omega, by omega⟩) ?_
    have hxx : ((x : ℕ) : ZMod x) = 0 := ZMod.natCast_self x
    have hw : ((n - (m + k * x + z) : ℕ) : ZMod x) = r := by
      rw [Nat.cast_sub hwz]
      push_cast
      rw [hxx, mul_zero, add_zero]
      rw [hc] at hzq
      linear_combination (-1 : ZMod x) * hzq
    rw [hw]
    exact hr
  have hQcard : Q.card = R.card := Finset.card_image_of_injective _ sub_right_injective
  have hinj : Set.InjOn (fun z : ℕ => (z : ZMod x)) (Finset.Icc lo hi : Set ℕ) := by
    intro z hz z' hz' h
    rw [Finset.coe_Icc] at hz hz'
    exact eq_of_mem_lastWindow (hZW z hz.1 hz.2) (hZW z' hz'.1 hz'.2) h
  have hZcard : Z.card = hi + 1 - lo := by
    rw [hZ, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  have hunion := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRZ, hQZ⟩)
  rw [Finset.card_union_of_disjoint hRQ] at hunion
  have hle := Finset.card_le_univ (R ∪ Q ∪ Z)
  rw [ZMod.card] at hle
  omega

/-- **Two slots with a reflected gap.** At a positive scale `a`, let `m` be members of scale `μ`
with `2t + μ < 1 + a` and `a ≤ t`. Suppose no member has scale strictly inside `(c₁, c₂)`, and
that `[α, β]` and its reflection `[C - β, C - α]`, with `C = 1 - μ - k a`, both lie in
`[t - a, t] ∩ [c₁, c₂]`. Then the window through `t` has `2 Z_a(t) ≤ a - (β - α)`. -/
theorem windowMass_le_of_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t μ c₁ c₂ α β : ℝ} {m : ℕ → ℕ} (k : ℕ) (hP : StandingProfile U S P a) (ha : 0 < a)
    (hm : ∀ᶠ n in U, m n ∈ S n) (hμ : Tendsto (fun n => (m n : ℝ) / n) U (𝓝 μ))
    (hgap : ∀ lo hi : ℝ, c₁ < lo → hi < c₂ →
      ∀ᶠ n : ℕ in U, ∀ z ∈ S n, lo * n ≤ z → (z : ℝ) ≤ hi * n → False)
    (hbud : 2 * t + μ < 1 + a) (hat : a ≤ t) (hαβ : α ≤ β) (hα : t - a ≤ α) (hβ : β ≤ t)
    (hα' : t - a ≤ 1 - μ - k * a - β) (hβ' : 1 - μ - k * a - α ≤ t) (hc₁ : c₁ ≤ α)
    (hc₂ : β ≤ c₂) (hc₁' : c₁ ≤ 1 - μ - k * a - β) (hc₂' : 1 - μ - k * a - α ≤ c₂) :
    2 * windowMass P a t ≤ a - (β - α) := by
  classical
  have hl := hP.le_atTop
  have hμ0 : 0 ≤ μ :=
    ge_of_tendsto' hμ fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases hαβ.eq_or_lt with rfl | hlt
  · have := windowMass_le_half hP ha (t := t) (by linarith)
    linarith
  have hxP : IsActualPeriod U S (fun n => leastPositive (S n)) a :=
    leastPositive_actualPeriod hP ha
  -- The cutoff through `t`, as an opaque sequence.
  obtain ⟨T, hT₁, hT₂, hT⟩ : ∃ T : ℕ → ℕ, (∀ n : ℕ, (T n : ℝ) ≤ t * n) ∧
      (∀ n : ℕ, t * n - 1 < T n) ∧ Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) :=
    ⟨fun n => ⌊t * n⌋₊, fun n => Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)),
      fun n => by linarith [Nat.lt_floor_add_one (t * n)],
      tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le (by linarith)))⟩
  have hR := projectedPrefixLimit U S P _ a hP.toIsProfile hxP T t hT
  have hM : Tendsto (fun n => ((m n + k * leastPositive (S n) : ℕ) : ℝ) / n) U
      (𝓝 (μ + k * a)) := by
    refine (hμ.add (hP.scale.const_mul (k : ℝ))).congr fun n => ?_
    push_cast
    ring
  -- The limits stay within `ε / 4` of their values.
  have hband {f : ℕ → ℕ} {c ε : ℝ} (hf : Tendsto (fun n => (f n : ℝ) / n) U (𝓝 c))
      (hε : 0 < ε) : ∀ᶠ n in U, (c - ε / 4) * n < f n ∧ (f n : ℝ) < (c + ε / 4) * n := by
    filter_upwards [hf.eventually (Ioo_mem_nhds (show c - ε / 4 < c by linarith)
      (show c < c + ε / 4 by linarith)), hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    exact ⟨(lt_div_iff₀ hn').mp hn.1, (div_lt_iff₀ hn').mp hn.2⟩
  -- For every small `ε` the bound holds up to `2ε`.
  have key : ∀ ε : ℝ, 0 < ε → ε < (β - α) / 4 → ε < (1 + a - 2 * t - μ) / 4 →
      2 * windowMass P a t + (β - α - 2 * ε) ≤ a := by
    intro ε hε hεβ hεb
    obtain ⟨lo, hlo₁, hlo₂⟩ : ∃ lo : ℕ → ℕ, (∀ n : ℕ, (α + ε) * n ≤ lo n) ∧
        ∀ n : ℕ, (lo n : ℝ) < (α + ε) * n + 1 :=
      ⟨fun n => ⌈(α + ε) * n⌉₊, fun n => Nat.le_ceil _,
        fun n => Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg n))⟩
    obtain ⟨hi, hhi₁, hhi₂⟩ : ∃ hi : ℕ → ℕ, (∀ n : ℕ, (hi n : ℝ) ≤ (β - ε) * n) ∧
        ∀ n : ℕ, (β - ε) * n - 1 < hi n :=
      ⟨fun n => ⌊(β - ε) * n⌋₊,
        fun n => Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n)),
        fun n => by linarith [Nat.lt_floor_add_one ((β - ε) * n)]⟩
    have hinv : ∀ᶠ n : ℕ in U, (16 : ℝ) < ε * n := by
      filter_upwards [hl (eventually_gt_atTop ⌈16 / ε⌉₊)] with n hn
      have h₁ : (16 / ε : ℝ) < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
      rw [div_lt_iff₀ hε] at h₁
      linarith
    have hcount : ∀ᶠ n : ℕ in U,
        ((2 * (rowResidues (S n) (leastPositive (S n)) (T n)).card : ℕ) : ℝ) / n +
          (β - α - 2 * ε) ≤ (leastPositive (S n) : ℝ) / n + 2 / n := by
      filter_upwards [hband hP.scale hε, hband hμ hε, hband hM hε, hinv, hm, hxP.mem, hP.omits,
        hgap (α + ε) (β - ε) (by linarith) (by linarith),
        hgap (1 - μ - k * a - β + ε / 2) (1 - μ - k * a - α - ε / 2) (by linarith)
          (by linarith), hl (eventually_gt_atTop 0)]
        with n hxn hmn hMn hn16 hmS hxS hnS hg hg' hn0
      push_cast at hMn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
      have hn1 : (0 : ℝ) ≤ n := hn'.le
      have hx0 : 0 < leastPositive (S n) := by
        have hεa : 0 < a - ε / 4 := by linarith
        have : (0 : ℝ) < leastPositive (S n) := by linarith [mul_pos hεa hn']
        exact_mod_cast this
      have hT₁ := hT₁ n
      have hT₂ := hT₂ n
      have hlo₁ := hlo₁ n
      have hlo₂ := hlo₂ n
      have hhi₁ := hhi₁ n
      have hhi₂ := hhi₂ n
      -- The products used below.
      have p₁ := mul_lt_mul_of_pos_right hεb hn'
      have p₂ := mul_lt_mul_of_pos_right hεβ hn'
      have p₃ := mul_le_mul_of_nonneg_right hα hn1
      have p₄ := mul_le_mul_of_nonneg_right hα' hn1
      have p₅ := mul_le_mul_of_nonneg_right hβ' hn1
      have p₆ := mul_le_mul_of_nonneg_right hat hn1
      have p₇ := mul_le_mul_of_nonneg_right hβ hn1
      -- The integer conditions of the finite form.
      have c₁ : 2 * T n + m n + 1 ≤ n + leastPositive (S n) := by
        have : (2 * T n + m n + 1 : ℝ) ≤ n + leastPositive (S n) := by linarith
        exact_mod_cast this
      have c₃ : T n < lo n + leastPositive (S n) := by
        have : (T n : ℝ) < lo n + leastPositive (S n) := by linarith
        exact_mod_cast this
      have c₄ : hi n ≤ T n := by
        have : (hi n : ℝ) ≤ T n := by linarith
        exact_mod_cast this
      have c₅ : m n + k * leastPositive (S n) + hi n ≤ n := by
        have : (m n + k * leastPositive (S n) + hi n : ℝ) ≤ n := by linarith
        exact_mod_cast this
      have c₆ : T n + (m n + k * leastPositive (S n) + hi n) < n + leastPositive (S n) := by
        have : (T n + (m n + k * leastPositive (S n) + hi n) : ℝ) <
            n + leastPositive (S n) := by linarith
        exact_mod_cast this
      have c₇ : n ≤ T n + (m n + k * leastPositive (S n) + lo n) := by
        have : (n : ℝ) ≤ T n + (m n + k * leastPositive (S n) + lo n) := by linarith
        exact_mod_cast this
      have hfin := card_rowResidues_gap_le (k := k) hxS hx0 hnS hmS c₁ c₃ c₄ c₅ (by omega)
        (by omega) (fun z h₁ h₂ hz => hg z hz (hlo₁.trans (by exact_mod_cast h₁))
          ((Nat.cast_le.mpr h₂).trans hhi₁))
        (fun z h₁ h₂ hz => by
          have hzM : m n + k * leastPositive (S n) + z ≤ n := by omega
          have hz₁ : (lo n : ℝ) ≤ z := by exact_mod_cast h₁
          have hz₂ : (z : ℝ) ≤ hi n := by exact_mod_cast h₂
          refine hg' _ hz ?_ ?_
          · rw [Nat.cast_sub hzM]
            push_cast
            linarith
          · rw [Nat.cast_sub hzM]
            push_cast
            linarith)
      have hlohi : lo n ≤ hi n + 1 := by
        have : (lo n : ℝ) ≤ hi n + 1 := by linarith
        exact_mod_cast this
      have hsub : ((hi n + 1 - lo n : ℕ) : ℝ) = hi n + 1 - lo n := by
        rw [Nat.cast_sub hlohi]
        push_cast
        ring
      have hfin' : ((2 * (rowResidues (S n) (leastPositive (S n)) (T n)).card : ℕ) : ℝ) +
          (hi n + 1 - lo n) ≤ leastPositive (S n) := by
        rw [← hsub]
        exact_mod_cast hfin
      rw [div_add' _ _ _ hn'.ne', ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hn1
    have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 2).mono_left hl
    have hlim : Tendsto (fun n : ℕ =>
        ((2 * (rowResidues (S n) (leastPositive (S n)) (T n)).card : ℕ) : ℝ) / n +
          (β - α - 2 * ε)) U (𝓝 (2 * windowMass P a t + (β - α - 2 * ε))) := by
      refine ((hR.const_mul 2).add tendsto_const_nhds).congr fun n => ?_
      push_cast
      ring
    have hrhs := hP.scale.add h2
    rw [add_zero] at hrhs
    exact le_of_tendsto_of_tendsto hlim hrhs hcount
  by_contra! hgt
  set ε := min (min ((β - α) / 8) ((1 + a - 2 * t - μ) / 8))
    ((2 * windowMass P a t - (a - (β - α))) / 4) with hεdef
  have hε₁ := min_le_left (min ((β - α) / 8) ((1 + a - 2 * t - μ) / 8))
    ((2 * windowMass P a t - (a - (β - α))) / 4)
  have hε₂ := min_le_right (min ((β - α) / 8) ((1 + a - 2 * t - μ) / 8))
    ((2 * windowMass P a t - (a - (β - α))) / 4)
  have hε₃ := min_le_left ((β - α) / 8) ((1 + a - 2 * t - μ) / 8)
  have hε₄ := min_le_right ((β - α) / 8) ((1 + a - 2 * t - μ) / 8)
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have := key ε hε (by linarith) (by linarith)
  linarith

/-- **Pairs below a band**. Suppose that eventually no member is `3x + o` with `lo n ≤ o ≤ hi n`,
where `0 ≤ lo < hi < b - a`, and that the prefix through `c` lies in `[x, y n]` with span of
scale `b - a`. Prefix members `x + o` with `o ≤ t = ⌊lo n⌋ + 1` pair off about the missing sum
`2x + t`, and none has `t < o ≤ hi n`, so `P(c) ≤ lo/2 + (b - a - hi)`. -/
theorem profile_le_of_band {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a b c lo hi : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a) (ha : 0 < a) (hlo : 0 ≤ lo)
    (hlohi : lo < hi) (hhi : hi < b - a)
    (hw : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hX : ∀ᶠ n in U, prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n))
    (hband : ∀ᶠ n in U, ∀ o : ℕ, 3 * leastPositive (S n) + o ∈ S n → lo * n ≤ o →
      (o : ℝ) ≤ hi * n → False) :
    P c ≤ lo / 2 + (b - a - hi) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let D (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  let t (n : ℕ) := ⌊lo * n⌋₊ + 1
  let h (n : ℕ) := ⌊hi * n⌋₊
  have hl := hP.le_atTop
  have hD : Tendsto (fun n => ((D n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hfl (θ : ℝ) (hθ : 0 ≤ θ) : Tendsto (fun n : ℕ => (⌊θ * n⌋₊ : ℝ) / n) U (𝓝 θ) :=
    tendsto_div_of_abs_sub_le hl (Eventually.of_forall (abs_floor_sub_le hθ))
  have hzero (r : ℝ) : Tendsto (fun n : ℕ => r / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat r).mono_left hl
  have hh := hfl hi (by linarith)
  have hgap := (hw.sub hh).eventually (lt_mem_nhds (show 0 < b - a - hi by linarith))
  have hsmall := (hzero 1).eventually (gt_mem_nhds (show 0 < hi - lo by linarith))
  -- The finite count `2|D| ≤ t + 1 + 2(y - x - h)`.
  have hcount : ∀ᶠ n in U, 2 * ((D n).card : ℝ) ≤
      (t n : ℝ) + 1 + 2 * (((y n - x n : ℕ) : ℝ) - h n) := by
    filter_upwards [hX, hband, hgap, hsmall, hl (eventually_gt_atTop 0),
      (leastPositive_actualPeriod hP ha).mem] with n hXn hbn hgn hsn hn0 hxS
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hfloor := Nat.floor_le (mul_nonneg hlo hn'.le)
    have htlo : lo * n ≤ (t n : ℝ) := by
      have := Nat.lt_floor_add_one (lo * n)
      simp only [t]
      push_cast
      linarith
    have hthi : (t n : ℝ) ≤ hi * n := by
      rw [div_lt_iff₀ hn'] at hsn
      simp only [t]
      push_cast
      nlinarith
    have hhy : h n ≤ y n - x n := by
      rw [← sub_div] at hgn
      have := (div_pos_iff_of_pos_right hn').mp hgn
      exact_mod_cast (show (h n : ℝ) ≤ ((y n - x n : ℕ) : ℝ) by linarith)
    have h2x : 2 * x n ∈ S n := by
      rw [two_mul]
      exact (S n).add_mem hxS hxS
    -- Members `x + o` with `o ≤ t` pair off about `2x + t`.
    have hN : 2 * x n + t n ∉ S n := fun hmem => hbn (t n) (by
      rw [show 3 * x n + t n = (2 * x n + t n) + x n by ring]
      exact (S n).add_mem hmem hxS) htlo hthi
    have hr := card_le_of_reflect (e := 1) (c := 0) one_pos hN (show x n ≤ x n + t n by omega)
      (show x n + t n ≤ 2 * x n + t n by omega) (Subsingleton.elim _ _)
      ((D n).filter (· ≤ x n + t n)) fun z hz => by
        obtain ⟨hzD, hzt⟩ := Finset.mem_filter.mp hz
        exact ⟨(mem_prefixMembers.mp hzD).2, (Finset.mem_Icc.mp (hXn hzD)).1, hzt,
          Subsingleton.elim _ _⟩
    rw [show 2 * x n + t n - (x n + t n) = x n by omega,
      show 2 * x n + t n - x n = x n + t n by omega, min_self, max_self] at hr
    -- No member `x + o` has `t < o ≤ h`.
    have hA₂ : (D n).filter (fun z => ¬ z ≤ x n + t n) ⊆ Finset.Icc (x n + h n + 1) (y n) := by
      intro z hz
      obtain ⟨hzD, hzt⟩ := Finset.mem_filter.mp hz
      have hzI := Finset.mem_Icc.mp (hXn hzD)
      refine Finset.mem_Icc.mpr ⟨?_, hzI.2⟩
      by_contra! hzh
      refine hbn (z - x n) ?_ ?_ ?_
      · rw [show 3 * x n + (z - x n) = z + 2 * x n by omega]
        exact (S n).add_mem (mem_prefixMembers.mp hzD).2 h2x
      · have h₁ : t n ≤ z - x n := by omega
        calc lo * n ≤ t n := htlo
          _ ≤ ((z - x n : ℕ) : ℝ) := by exact_mod_cast h₁
      · have h₁ : z - x n ≤ h n := by omega
        calc ((z - x n : ℕ) : ℝ) ≤ h n := by exact_mod_cast h₁
          _ ≤ hi * n := Nat.floor_le (mul_nonneg (by linarith) hn'.le)
    have hc₂ := Finset.card_le_card hA₂
    rw [Nat.card_Icc] at hc₂
    have hsplit := Finset.card_filter_add_card_filter_not (s := D n)
      (fun z => z ≤ x n + t n)
    have hnat : 2 * (D n).card ≤ t n + 1 + 2 * (y n - x n - h n) := by omega
    calc 2 * ((D n).card : ℝ) = ((2 * (D n).card : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((t n + 1 + 2 * (y n - x n - h n) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = _ := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hhy]
        push_cast
        ring
  -- The limit.
  have ht : Tendsto (fun n => ((t n : ℝ) + 1) / n) U (𝓝 lo) := by
    have := (hfl lo hlo).add (hzero 2)
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [t]
    push_cast
    ring
  have hle := le_of_tendsto_of_tendsto (hD.const_mul 2) (ht.add ((hw.sub hh).const_mul 2)) (by
    filter_upwards [hcount, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have e₁ : 2 * (((D n).card : ℝ) / n) = (2 * (D n).card) / n := by ring
    have e₂ : ((t n : ℝ) + 1) / n + 2 * (((y n - x n : ℕ) : ℝ) / n - (h n : ℝ) / n) =
        ((t n : ℝ) + 1 + 2 * (((y n - x n : ℕ) : ℝ) - h n)) / n := by ring
    rw [e₁, e₂]
    exact div_le_div_of_nonneg_right hn hn'.le)
  linarith

end Erdos361.T3
