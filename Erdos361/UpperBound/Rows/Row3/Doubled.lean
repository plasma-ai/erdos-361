module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.Certificates.Row3Direct.Cover
import Erdos361.Certificates.Row3Rank.Cover
import Erdos361.UpperBound.Anchors.A1.Doubled
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Row 3: the doubled pair on range D from its certificates

On multiples of `60060` with `a ≥ a₀ = 1099/20000`, the doubled pair argument of anchor A1
applies at the cutoff `c = 67/220`, with the least positive member as the period and target
`μ = 3/55`. Since `60060 ∣ n`, the index `e` is odd with `e ∤ 15015`, so `e = 9` or `e ≥ 17`.
Two finite statements over `ℚ` close it: `DoubledRank`, the rank bound at odd indices `e ≥ 17`
with `e ∤ 15015`, and `DoubledDirect`, the direct-class bound at `e = 9`. The certificates
`Certificates.Row3Rank` and `Certificates.Row3Direct` prove them. The heights come from
`A1.direct_height`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row3

open Shared

/-- **The doubled pair of range D**. On multiples of `60060` with scale `a ≥ 1099/20000` and
excess at `c = 67/220`, two cutoffs within the budget `2(u + v) ≤ 1 + a` have projected masses
modulo the least positive member totalling at most `a/2`. -/
def DoubledPair : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n) → 1099 / 20000 ≤ a →
    3 / 55 < P (67 / 220) →
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ a / 2

/-- **The rank bound of the doubled pair**. For odd `e ≥ 17` with
`e ∤ 15015`, every `ν ≤ (e - 1)/2` and nondecreasing scales `λ ≥ a₀` of the ranks
`1, …, ν` that satisfy the rank claim with `ℓ₀ = 1/2 + a₀` give
`(c - a₀ + ∑_{j ≤ ν} (c - λ j))/e ≤ μ`. -/
def DoubledRank : Prop :=
  ∀ (e : ℕ), Odd e → 17 ≤ e → ¬ e ∣ 15015 → ∀ (ν : ℕ) (lam : ℕ → ℚ),
    2 * ν + 1 ≤ e → (∀ j, 1 ≤ j → j ≤ ν → 1099 / 20000 ≤ lam j) →
    (∀ j j', 1 ≤ j → j ≤ j' → j' ≤ ν → lam j ≤ lam j') →
    (∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      1 / 2 + 1099 / 20000 ≤ ∑ i, lam (js i)) →
    (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j)) / e ≤ 3 / 55

/-- **The direct class of the doubled pair**. At `e = 9` with target label
`b = 3`, let `C ∋ 0` have four labels with `b ∉ C + C`, and let the occupied nonzero labels `L`
avoid `b - C`, with scales `a₀ ≤ λ r ≤ c` that satisfy the pure and mixed height conditions.
Then `(c - a₀ + ∑_{r ∈ L} (c - λ r))/9 ≤ μ`. -/
def DoubledDirect : Prop :=
  ∀ (C L : Finset (ZMod 9)) (lam : ZMod 9 → ℚ),
    (0 : ZMod 9) ∈ C → 2 * C.card + 1 = 9 → (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ + c₂ ≠ 3) →
    (0 : ZMod 9) ∉ L → (∀ r ∈ L, 3 - r ∉ C) →
    (∀ r ∈ L, 1099 / 20000 ≤ lam r ∧ lam r ≤ 67 / 220) →
    (∀ r ∈ L, ∀ h : ℕ, 1 ≤ h → h ≤ 9 → 3 - h * r ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r) →
    (∀ r ∈ L, ∀ t ∈ L, r ≠ t → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → h + k ≤ 9 →
      3 - h * r - k * t ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r + k * lam t) →
    (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - lam r)) / 9 ≤ 3 / 55

theorem rank_real (hR : DoubledRank) (e : ℕ) (he : Odd e) (h17 : 17 ≤ e)
    (heM : ¬ e ∣ 15015) (ν : ℕ) (lam : ℕ → ℝ) (h2ν : 2 * ν + 1 ≤ e)
    (hlow : ∀ j, 1 ≤ j → j ≤ ν → 1099 / 20000 ≤ lam j)
    (hmono : ∀ j j', 1 ≤ j → j ≤ j' → j' ≤ ν → lam j ≤ lam j')
    (hclaim : ∀ (k : ℕ) (js : Fin k → ℕ), (∀ i, 1 ≤ js i ∧ js i ≤ ν) →
      (∀ d : ℕ, 1 < d → d ∣ e → ¬ d ∣ 15015 →
        (if d = e then (e + 1) / 2 else (d - 1) / 2) ≤ ∑ i, js i * d / e) →
      1 / 2 + 1099 / 20000 ≤ ∑ i, lam (js i)) :
    (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j)) / e ≤ 3 / 55 := by
  have he0 : (0 : ℝ) < e := by
    have : 0 < e := by omega
    exact_mod_cast this
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ((ν + 1) / ε)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  -- Round every scale up to the grid `ℤ / M`.
  set lamQ : ℕ → ℚ := fun j => (⌈lam j * M⌉ : ℚ) / M with hlamQ
  have hcast (j : ℕ) : (lamQ j : ℝ) = (⌈lam j * M⌉ : ℝ) / M := by
    rw [hlamQ]
    push_cast
    rfl
  have hup (j : ℕ) : lam j ≤ lamQ j := by
    rw [hcast, le_div_iff₀ hM0]
    exact Int.le_ceil _
  have hclose (j : ℕ) : (lamQ j : ℝ) < lam j + 1 / M := by
    rw [hcast, div_lt_iff₀ hM0, add_mul, one_div_mul_cancel hM0.ne']
    exact Int.ceil_lt_add_one _
  have hcert := hR e he h17 heM ν lamQ h2ν
    (fun j h1 h2 => (Rat.cast_le (K := ℝ)).mp (by push_cast; exact (hlow j h1 h2).trans (hup j)))
    (fun j j' h1 h2 h3 => by
      have h := Int.ceil_mono (mul_le_mul_of_nonneg_right (hmono j j' h1 h2 h3) hM0.le)
      have h' : (⌈lam j * M⌉ : ℚ) ≤ ⌈lam j' * M⌉ := by exact_mod_cast h
      exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg M))
    (fun k js hjs hd => (Rat.cast_le (K := ℝ)).mp (by
      push_cast
      exact (hclaim k js hjs hd).trans (Finset.sum_le_sum fun i _ => hup (js i))))
  have hcertR : (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - (lamQ j : ℝ))) / e ≤
      3 / 55 := by
    have := (Rat.cast_le (K := ℝ)).mpr hcert
    push_cast at this
    exact this
  -- The rounding costs at most `ν / M < ε`.
  have herr : ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j) ≤
      ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - (lamQ j : ℝ)) + ν / M := by
    have h₁ : ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j) ≤
        ∑ j ∈ Finset.Icc 1 ν, ((67 / 220 - (lamQ j : ℝ)) + 1 / M) :=
      Finset.sum_le_sum fun j _ => by linarith [hclose j]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one_div] at h₁
    exact h₁
  have hνM : (ν : ℝ) / M < ε := by
    rw [div_lt_iff₀ hM0]
    rw [div_lt_iff₀ hε] at hM
    linarith
  have he1 : (1 : ℝ) ≤ e := by
    have : 1 ≤ e := by omega
    exact_mod_cast this
  calc (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lam j)) / e
      ≤ (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - (lamQ j : ℝ)) + ν / M) / e :=
        div_le_div_of_nonneg_right (by linarith) he0.le
    _ = (67 / 220 - 1099 / 20000 + ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - (lamQ j : ℝ))) / e +
        ν / M / e := add_div _ _ _
    _ < 3 / 55 + ε := by
        refine add_lt_add_of_le_of_lt hcertR ?_
        rw [div_lt_iff₀ he0]
        nlinarith [div_nonneg (Nat.cast_nonneg ν) hM0.le]

/-- **The direct classes for real scales.** Rounding the scales up to the grid `ℤ / (220 M)`, which
contains `c`, keeps their bounds `a₀ ≤ λ ≤ c` and the height conditions, so the bound of
`DoubledDirect` holds for real scales. -/
theorem direct_real (hD : DoubledDirect) (C L : Finset (ZMod 9)) (lam : ZMod 9 → ℝ)
    (h0C : (0 : ZMod 9) ∈ C) (hC : 2 * C.card + 1 = 9) (hCC : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ + c₂ ≠ 3)
    (hL0 : (0 : ZMod 9) ∉ L) (hLC : ∀ r ∈ L, 3 - r ∉ C)
    (hlam : ∀ r ∈ L, 1099 / 20000 ≤ lam r ∧ lam r ≤ 67 / 220)
    (hpure : ∀ r ∈ L, ∀ h : ℕ, 1 ≤ h → h ≤ 9 → 3 - h * r ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r)
    (hmixed : ∀ r ∈ L, ∀ t ∈ L, r ≠ t → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → h + k ≤ 9 →
      3 - h * r - k * t ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r + k * lam t) :
    (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - lam r)) / 9 ≤ 3 / 55 := by
  have he0 : (0 : ℝ) < 9 := by norm_num
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt ((L.card + 1) / ε)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  -- Round every scale up to the grid `ℤ / (220 M)`.
  have hN0 : (0 : ℝ) < 220 * M := by positivity
  set lamQ : ZMod 9 → ℚ := fun r => (⌈lam r * (220 * M)⌉ : ℚ) / (220 * M) with hlamQ
  have hcast (r : ZMod 9) : (lamQ r : ℝ) = (⌈lam r * (220 * M)⌉ : ℝ) / (220 * M) := by
    rw [hlamQ]
    push_cast
    rfl
  have hup (r : ZMod 9) : lam r ≤ lamQ r := by
    rw [hcast, le_div_iff₀ hN0]
    exact Int.le_ceil _
  have hclose (r : ZMod 9) : (lamQ r : ℝ) < lam r + 1 / M := by
    have h₁ : (lamQ r : ℝ) < lam r + 1 / (220 * M) := by
      rw [hcast, div_lt_iff₀ hN0, add_mul, one_div_mul_cancel hN0.ne']
      exact Int.ceil_lt_add_one _
    have h₂ : (1 : ℝ) / (220 * M) ≤ 1 / M := one_div_le_one_div_of_le hM0 (by linarith)
    linarith
  have hcap (r : ZMod 9) (hr : lam r ≤ 67 / 220) : (lamQ r : ℝ) ≤ 67 / 220 := by
    rw [hcast, div_le_iff₀ hN0]
    have h₁ : lam r * (220 * M) ≤ ((67 * M : ℤ) : ℝ) := by push_cast; nlinarith
    have h₂ : (⌈lam r * (220 * M)⌉ : ℝ) ≤ ((67 * M : ℤ) : ℝ) := by
      exact_mod_cast Int.ceil_le.mpr h₁
    push_cast at h₂
    linarith
  have hcert := hD C L lamQ h0C hC hCC hL0 hLC
    (fun r hr => ⟨(Rat.cast_le (K := ℝ)).mp (by push_cast; exact (hlam r hr).1.trans (hup r)),
      (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hcap r (hlam r hr).2)⟩)
    (fun r hr h h1 h2 hC' => (Rat.cast_le (K := ℝ)).mp (by
      push_cast
      exact (hpure r hr h h1 h2 hC').trans
        (mul_le_mul_of_nonneg_left (hup r) (Nat.cast_nonneg h))))
    (fun r hr t ht hrt h k h1 k1 hhk hC' => (Rat.cast_le (K := ℝ)).mp (by
      push_cast
      exact (hmixed r hr t ht hrt h k h1 k1 hhk hC').trans (add_le_add
        (mul_le_mul_of_nonneg_left (hup r) (Nat.cast_nonneg h))
        (mul_le_mul_of_nonneg_left (hup t) (Nat.cast_nonneg k)))))
  have hcertR : (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - (lamQ r : ℝ))) / 9 ≤ 3 / 55 := by
    have := (Rat.cast_le (K := ℝ)).mpr hcert
    push_cast at this
    exact this
  -- The rounding costs at most `|L| / M < ε`.
  have herr : ∑ r ∈ L, (67 / 220 - lam r) ≤
      ∑ r ∈ L, (67 / 220 - (lamQ r : ℝ)) + L.card / M := by
    have h₁ : ∑ r ∈ L, (67 / 220 - lam r) ≤ ∑ r ∈ L, ((67 / 220 - (lamQ r : ℝ)) + 1 / M) :=
      Finset.sum_le_sum fun r _ => by linarith [hclose r]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at h₁
    exact h₁
  have hLM : (L.card : ℝ) / M < ε := by
    rw [div_lt_iff₀ hM0]
    rw [div_lt_iff₀ hε] at hM
    linarith
  calc (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - lam r)) / 9
      ≤ (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - (lamQ r : ℝ)) + L.card / M) / 9 :=
        div_le_div_of_nonneg_right (by linarith) he0.le
    _ = (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - (lamQ r : ℝ))) / 9 + L.card / M / 9 :=
        add_div _ _ _
    _ < 3 / 55 + ε := by
        refine add_lt_add_of_le_of_lt hcertR ?_
        rw [div_lt_iff₀ he0]
        nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) L.card) hM0.le]

/-- **The doubled pair, the contradiction**. On multiples of `60060`, under excess with
`a ≥ 1099/20000`, a pair of cutoffs within the budget with `z(u) + z(v) > a/2` gives
`P(c) ≤ μ`. -/
theorem doubled_false (hR : DoubledRank) (hD : DoubledDirect) {U : Ultrafilter ℕ}
    {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (ha : 1099 / 20000 ≤ a) (hH : 3 / 55 < P (67 / 220)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbud : 2 * (u + v) ≤ 1 + a)
    (hgt : a / 2 < windowMass P a u + windowMass P a v) : False := by
  classical
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  have hconst (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hE : Tendsto (fun n : ℕ => (⌊(67 / 220 : ℝ) * n⌋₊ : ℝ) / n) U (𝓝 (67 / 220)) :=
    tendsto_div_of_abs_sub_le hl
      (Eventually.of_forall (abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 67 / 220)))
  have hEn (n : ℕ) : ⌊(67 / 220 : ℝ) * n⌋₊ ≤ n :=
    Nat.floor_le_of_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  -- Saturation, with tails from `(1/2 - a) n`.
  obtain ⟨e, b, C, θ, heodd, -, hb0, h0C, hCcard, hbC, hθ, hb, htail⟩ :=
    pairSaturation U S P a (fun n => leastPositive (S n)) a u v
      (windowMass P a u + windowMass P a v - a / 2) hP
      (h60060.mono fun n h => (by norm_num : 2 ∣ 60060).trans h) (leastPositive_actualPeriod hP ha0)
      hu hv hbud (by ring) (by linarith)
  have hbCC (c₁ c₂ : ZMod e) (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) : c₁ + c₂ ≠ b := fun h =>
    hbC (Finset.mem_add.mpr ⟨c₁, h₁, c₂, h₂, h⟩)
  clear hbC
  have he1 : 1 ≤ e := heodd.pos
  have : NeZero e := ⟨heodd.pos.ne'⟩
  have has : a ≤ 67 / 220 := by
    by_contra h
    push Not at h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (67 / 220) h.le
    linarith
  -- `e ∤ 15015`, since `60060 ∣ n` and `b ≠ 0`.
  have hndvd (d : ℕ) (hd : d ∣ 15015) (hnd : ∀ᶠ n in (U : Filter ℕ), ¬ d ∣ n) : False := by
    obtain ⟨n, hn, hnd⟩ := (h60060.and hnd).exists
    exact hnd (hd.trans ((by norm_num : 15015 ∣ 60060).trans hn))
  have heM : ¬ e ∣ 15015 := fun hd => hndvd e hd (hb.mono fun n hn hen => hb0 (by
    rw [← hn, ZMod.natCast_eq_zero_iff]
    exact hen))
  -- The label masses and their rows.
  have hmass (r : ZMod e) : ∃ m : ℝ, 0 ≤ m ∧ m ≤ e ∧ Tendsto (fun n =>
      (e * (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).card : ℝ) / n) U (𝓝 m) := by
    refine boundedTendsto U
      (fun n => (e * (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).card : ℝ) / n) 0 e
      (Eventually.of_forall fun n => ⟨by positivity, ?_⟩)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard : (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).card ≤ n := by
      refine (Finset.card_le_card fun z hz => ?_).trans ((Nat.card_Icc 1 n).le.trans (by omega))
      obtain ⟨⟨h1, hzE⟩, -⟩ := mem_labelMembers.mp hz
      exact Finset.mem_Icc.mpr ⟨h1, hzE.trans (hEn n)⟩
    rw [div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg e)
  choose μ hμ0 hμe hμ using hmass
  clear hμe
  obtain ⟨hempty, hpack, -, -, -⟩ := pairCapRows U S P a (67 / 220) (1 / 2 - a) e b C θ μ
    hP he1 (by norm_num) (by linarith) (by linarith) has h0C hθ hb htail hμ
  -- `e P(s)` is the total label mass.
  have hPs : P (67 / 220) * e = ∑ r, μ r := by
    refine tendsto_nhds_unique (((hP.tendsto (67 / 220)).mul_const (e : ℝ)).congr fun n => ?_)
      ((tendsto_finsetSum _ fun r _ => hμ r).congr fun n => (Finset.sum_div _ _ _).symm)
    simp only [prefixDensity]
    rw [← Finset.mul_sum, ← Nat.cast_sum, sum_card_labelMembers]
    ring
  -- The nonzero labels of positive mass.
  set L := Finset.univ.filter (fun r : ZMod e => r ≠ 0 ∧ 0 < μ r) with hL
  have hmemL {r : ZMod e} : r ∈ L ↔ r ≠ 0 ∧ 0 < μ r := by simp [hL]
  have hsumL : ∑ r, μ r = μ 0 + ∑ r ∈ L, μ r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    congr 1
    refine (Finset.sum_subset (fun r hr => Finset.mem_erase.mpr ⟨(hmemL.mp hr).1,
      Finset.mem_univ _⟩) fun r hr hrL => ?_).symm
    have hr0 := (Finset.mem_erase.mp hr).1
    have : ¬ 0 < μ r := fun h => hrL (hmemL.mpr ⟨hr0, h⟩)
    linarith [hμ0 r]
  have hLb (c : ZMod e) (hc : c ∈ C) : b - c ∉ L := fun h => by
    have := (hmemL.mp h).2
    rw [hempty c hc] at this
    exact lt_irrefl 0 this
  -- The least member of each label in `[1, s n]`, and its scale.
  obtain ⟨m, hm⟩ : ∃ m : ZMod e → ℕ → ℕ, ∀ r n, m r n =
      if h : (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).Nonempty then
        (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).min' h else 0 := ⟨_, fun _ _ => rfl⟩
  have hmle (r : ZMod e) (n : ℕ) : m r n ≤ ⌊(67 / 220 : ℝ) * n⌋₊ := by
    rw [hm]
    split_ifs with h
    · exact (mem_labelMembers.mp (Finset.min'_mem _ h)).1.2
    · exact Nat.zero_le _
  have hlam (r : ZMod e) : ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      Tendsto (fun n => (m r n : ℝ) / n) U (𝓝 l) := by
    refine boundedTendsto U (fun n => (m r n : ℝ) / n) 0 1
      (Eventually.of_forall fun n => ⟨by positivity, ?_⟩)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : m r n ≤ n := (hmle r n).trans (Nat.floor_le_of_le (by nlinarith))
    rw [div_le_one hn']
    exact_mod_cast this
  choose lamR hlam0 hlam1 hlamR using hlam
  clear hlam0 hlam1
  have hpres (r : ZMod e) (hr : r ∈ L) :
      ∀ᶠ n : ℕ in (U : Filter ℕ), (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).Nonempty := by
    filter_upwards [(hμ r).eventually (lt_mem_nhds (hmemL.mp hr).2)] with n hn
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  have hmin (r : ZMod e) (n : ℕ) (h : (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).Nonempty) :
      m r n = (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).min' h := by
    rw [hm, dite_eq_left h]
  have hmmem (r : ZMod e) (hr : r ∈ L) :
      ∀ᶠ n : ℕ in (U : Filter ℕ), m r n ∈ labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r :=
    (hpres r hr).mono fun n h => by rw [hmin r n h]; exact Finset.min'_mem _ h
  have hlamA (r : ZMod e) (hr : r ∈ L) : a ≤ lamR r := by
    refine le_of_eventually_le_div hP.scale (hlamR r) ((hmmem r hr).mono fun n h => ?_)
    obtain ⟨⟨h1, -⟩, hS, -⟩ := mem_labelMembers.mp h
    have : leastPositive (S n) ≤ m r n := Nat.sInf_le ⟨h1, hS⟩
    exact_mod_cast this
  have hlams (r : ZMod e) : lamR r ≤ 67 / 220 :=
    le_of_eventually_le_div (hlamR r) hE (Eventually.of_forall fun n => by
      exact_mod_cast hmle r n)
  -- A label's members lie in `[m_r, s n]`, so `μ r ≤ s - λ_r`.
  have hμlam (r : ZMod e) (hr : r ∈ L) : μ r ≤ 67 / 220 - lamR r := by
    have hbound : ∀ᶠ n : ℕ in (U : Filter ℕ),
        (e : ℝ) * (labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r).card ≤
          max 0 ((⌊(67 / 220 : ℝ) * n⌋₊ : ℝ) - m r n + e) := by
      filter_upwards [hpres r hr] with n hne
      have := mul_card_le_of_modEq (F := labelMembers (S n) ⌊(67 / 220 : ℝ) * n⌋₊ e r) (A := m r n)
        (B := ⌊(67 / 220 : ℝ) * n⌋₊)
        (fun z hz => ⟨by rw [hmin r n hne]; exact_mod_cast Finset.min'_le _ z hz,
          by exact_mod_cast (mem_labelMembers.mp hz).1.2⟩)
        fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
          ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm)
      exact_mod_cast this
    have := le_of_eventually_le_div (hμ r)
      (tendsto_max_div (hconst 0) (tendsto_add_div (tendsto_sub_div hE (hlamR r)) (hconst e)))
      hbound
    rw [add_zero, max_eq_right (by linarith [hlams r])] at this
    exact this
  -- The bound of the certificates, through `μ r ≤ c - λ_r`.
  have he0 : (0 : ℝ) < e := by exact_mod_cast he1
  have hfinal : (μ 0 + ∑ r ∈ L, μ r) / e ≤
      (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - lamR r)) / e := by
    refine div_le_div_of_nonneg_right ?_ he0.le
    have := Finset.sum_le_sum fun r hr => hμlam r hr
    linarith [hpack 0]
  have hsmall : ∀ e' < 17, e' % 2 = 1 → ¬ e' ∣ 15015 → e' = 9 := by decide
  have hcert : (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - lamR r)) / e ≤ 3 / 55 := by
    by_cases hdir : e = 9
    · -- The direct class, after a unit carries `b` to the target label `3`.
      subst hdir
      obtain ⟨w, w', hww, hwb⟩ := exists_normalizingUnit 9 (by decide) b hb0 fun _ => by
        obtain ⟨n, hn, hbn⟩ := (h60060.and hb).exists
        obtain ⟨m, rfl⟩ : 3 ∣ n := (by norm_num : 3 ∣ 60060).trans hn
        exact ⟨m, by rw [← hbn]; push_cast; ring⟩
      rw [ite_eq_left rfl] at hwb
      have hw'w : w' * w = 1 := by rw [mul_comm]; exact hww
      have hcancel (x : ZMod 9) : w' * (w * x) = x := by rw [← mul_assoc, hw'w, one_mul]
      have hinj : Function.Injective (fun x : ZMod 9 => w * x) := fun x x' h => by
        rw [← hcancel x, ← hcancel x']
        exact congrArg (w' * ·) h
      have hback (y : ZMod 9) (hy : y ∈ C.image (fun x => w * x)) : w' * y ∈ C := by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
        rw [hcancel]
        exact hc
      have hshift (x y : ZMod 9) (h k : ℕ) :
          w' * (3 - h * (w * x) - k * (w * y)) =
            b - h * x - k * y := by
        rw [← hwb]
        linear_combination (b - h * x - k * y) * hw'w
      -- Least members of the labels of `L` and their scales.
      have hm (x : ZMod 9) (hx : x ∈ L) : ∀ᶠ n in U, m x n ∈ S n ∧ (m x n : ZMod 9) = x :=
        (hmmem x hx).mono fun n h => (mem_labelMembers.mp h).2
      have hheight (x y : ZMod 9) (hx : x ∈ L) (hy : y ∈ L) (h k : ℕ)
          (hC : b - h * x - k * y ∈ C) : 1 / 2 + 1099 / 20000 ≤ h * lamR x + k * lamR y := by
        have := A1.direct_height hP (C₀ := 1 / 2 - a) (by linarith) hθ hb htail h k (hm x hx)
          (hm y hy) (hlamR x) (hlamR y) hC
        linarith
      have hcert := direct_real hD (C.image (fun x => w * x)) (L.image (fun x => w * x))
        (fun x => lamR (w' * x)) (Finset.mem_image.mpr ⟨0, h0C, mul_zero w⟩)
        (by rw [Finset.card_image_of_injective _ hinj]; exact hCcard)
        (fun c₁ h₁ c₂ h₂ h => hbCC _ _ (hback c₁ h₁) (hback c₂ h₂) (by
          rw [← mul_add, h, ← hwb, hcancel]))
        (fun h0 => by
          obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0
          have := congrArg (w' * ·) hx0
          simp only [hcancel, mul_zero] at this
          exact (hmemL.mp (this ▸ hx)).1 rfl)
        (fun y hy hC => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          refine hLb (w' * (3 - w * x)) (hback _ hC) ?_
          have := hshift x 0 1 0
          simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at this
          rw [this, sub_sub_cancel]
          exact hx)
        (fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          rw [hcancel]
          exact ⟨ha.trans (hlamA x hx), hlams x⟩)
        (fun y hy h h1 _ hC => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          have hC' := hback _ hC
          have := hshift x 0 h 0
          simp only [Nat.cast_zero, zero_mul, sub_zero] at this
          rw [this] at hC'
          have := hheight x x hx hx h 0 (by simpa using hC')
          rw [hcancel]
          simpa using this)
        (fun y hy y' hy' _ h k _ _ _ hC => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
          have hC' := hback _ hC
          rw [hshift] at hC'
          rw [hcancel, hcancel]
          exact hheight x x' hx hx' h k hC')
      rw [Finset.sum_image fun x _ x' _ h => hinj h] at hcert
      simp only [hcancel] at hcert
      exact hcert
    · -- The rank bound.
      have h17 : 17 ≤ e := by
        by_contra h
        exact hdir (hsmall e (by omega) (Nat.odd_iff.mp heodd) heM)
      -- Sort the labels of `L` by scale.
      set ν := L.card with hν
      set f : Fin ν → ℝ := fun i => lamR (L.equivFin.symm i) with hf
      have hσ : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
      obtain ⟨r, hr⟩ : ∃ r : ℕ → ZMod e, ∀ j (h : 1 ≤ j ∧ j ≤ ν),
          r j = L.equivFin.symm (Tuple.sort f ⟨j - 1, by omega⟩) :=
        ⟨fun j => if h : 1 ≤ j ∧ j ≤ ν then L.equivFin.symm (Tuple.sort f ⟨j - 1, by omega⟩) else 0,
          fun j h => dite_eq_left h⟩
      have hrL (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ ν) : r j ∈ L := by
        rw [hr j ⟨h1, h2⟩]
        exact (L.equivFin.symm _).2
      have hrinj (j j' : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ ν) (h1' : 1 ≤ j') (h2' : j' ≤ ν)
          (h : r j = r j') : j = j' := by
        rw [hr j ⟨h1, h2⟩, hr j' ⟨h1', h2'⟩] at h
        have := (Tuple.sort f).injective (L.equivFin.symm.injective (Subtype.ext h))
        rw [Fin.mk.injEq] at this
        omega
      have hrmono (j j' : ℕ) (h1 : 1 ≤ j) (hjj' : j ≤ j') (h2' : j' ≤ ν) :
          lamR (r j) ≤ lamR (r j') := by
        rw [hr j ⟨h1, by omega⟩, hr j' ⟨by omega, h2'⟩]
        exact hσ (Fin.mk_le_mk.mpr (by omega))
      -- The rank inequality.
      have hrank := pairCapRank U S P a (67 / 220) e b C θ ν r (fun j => lamR (r j)) hP heodd
        (by norm_num) h0C hCcard hθ hb htail
        (fun j h1 h2 => ⟨(hmemL.mp (hrL j h1 h2)).1, m (r j), hmmem _ (hrL j h1 h2), hlamR _⟩)
        (fun j j' h1 hlt h2 => ⟨fun h => by
          have := hrinj j j' h1 (by omega) (by omega) h2 h
          omega, hrmono j j' h1 hlt.le h2⟩)
      have h2ν : 2 * ν + 1 ≤ e := by
        have hdisj : Disjoint L (C.image (fun c => b - c)) := by
          rw [Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx'
          exact hLb c hc hx
        have h0 : (0 : ZMod e) ∉ L ∪ C.image (fun c => b - c) := by
          rw [Finset.mem_union, not_or]
          refine ⟨fun h => (hmemL.mp h).1 rfl, fun h => ?_⟩
          obtain ⟨c, hc, hc0⟩ := Finset.mem_image.mp h
          have hcb : c = b := (sub_eq_zero.mp hc0).symm
          exact hbCC c 0 hc h0C (by rw [add_zero, hcb])
        have := Finset.card_le_univ (insert 0 (L ∪ C.image (fun c => b - c)))
        rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ sub_right_injective, ZMod.card] at this
        omega
      have hsumLj :
          ∑ x ∈ L, (67 / 220 - lamR x) = ∑ j ∈ Finset.Icc 1 ν, (67 / 220 - lamR (r j)) := by
        symm
        refine Finset.sum_bij (fun j _ => r j)
          (fun j hj => hrL j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
          (fun j hj j' hj' h => hrinj j j' (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
            (Finset.mem_Icc.mp hj').1 (Finset.mem_Icc.mp hj').2 h)
          (fun x hx => ?_) fun j _ => rfl
        set i := (Tuple.sort f).symm (L.equivFin ⟨x, hx⟩) with hi
        refine ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [hr _ ⟨by omega, by omega⟩]
        have hi' : (⟨i.val + 1 - 1, by omega⟩ : Fin ν) = i := Fin.ext (by simp)
        rw [hi', hi, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      rw [hsumLj]
      exact rank_real hR e heodd h17 heM ν (fun j => lamR (r j)) h2ν
        (fun j h1 h2 => ha.trans (hlamA _ (hrL j h1 h2))) hrmono
        (fun k js hjs hd => by
          have := hrank k js hjs fun d hd1 hdvd hnd => hd d hd1 hdvd fun hM => hndvd d hM hnd
          linarith)
  have hPeq : P (67 / 220) = (μ 0 + ∑ r ∈ L, μ r) / e := by
    rw [← hsumL, ← hPs]
    field_simp
  linarith

/-- **The rank bound of the doubled pair**, by the certificate `Certificates.A1Rank`. -/
theorem doubledRank : DoubledRank := Certificates.Row3Rank.rankBound_le

/-- **The direct classes of the doubled pair**, by the certificate `Certificates.A1Direct`. -/
theorem doubledDirect : DoubledDirect := Certificates.Row3Direct.directBound

/-- **The doubled pair** (A1 bridge). -/
theorem doubledPair : DoubledPair := by
  intro U S P a hP h60060 ha hH u v hu hv hbud
  by_contra hgt
  push Not at hgt
  exact doubled_false doubledRank doubledDirect hP h60060 ha hH hu hv hbud hgt

end Erdos361.Row3
