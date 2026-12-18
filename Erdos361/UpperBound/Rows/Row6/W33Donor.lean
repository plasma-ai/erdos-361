module

public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Row 6 on `[1/8, 17/133]`: the sixfold projected donor

The donor is the prefix of `S_n` through a cutoff `T_n ~ q n` with `6 T_n < n + x_n`. The
sixfold word of its residues `R` misses the target modulo `x_n`. Kneser's theorem on three
copies of `R + R` gives a quotient order `e ∣ x_n` with `9 |C| ≤ 2 e` for the projection `C`
of `R`, and `3 |R + R| e ≤ (e + 1) x_n`. An order of scale zero would give
`9 P(q) ≤ 2 (q - a)`. An order of positive scale bounds `|R + R|/n` by `a/3` in the limit.
Above `3x_n` the ordinary double loses at most `max (2q - 3a) 0` in the limit. With an upper
bound `ε` on that loss, Freiman's theorem gives Lev type `(d, 1)` with `d ≤ 4` and span
`w ≤ d (a/3 + ε - P(q))`. The Row 6 application has `ε = 0`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- At one target with the sixfold budget, some quotient order `e ∣ x` makes the projection `C`
of `R = R(T)` small, `9 |C| ≤ 2 e`, and bounds the double: `3 |R + R| e ≤ (e + 1) x`. -/
theorem doubled_quotient (S : AddSubmonoid ℕ) (n x T : ℕ) :
    ∃ e : ℕ, n ∉ S → 420 ∣ n → x ∈ S → 0 < x → 6 * T + 1 ≤ n + x →
      0 < e ∧ e ∣ x ∧
      9 * ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card ≤ 2 * e ∧
      3 * (rowResidues S x T + rowResidues S x T).card * e ≤ (e + 1) * x := by
  classical
  by_cases hyp : n ∉ S ∧ 420 ∣ n ∧ x ∈ S ∧ 0 < x ∧ 6 * T + 1 ≤ n + x
  swap
  · exact ⟨0, fun h₁ h₂ h₃ h₄ h₅ => absurd ⟨h₁, h₂, h₃, h₄, h₅⟩ hyp⟩
  obtain ⟨hn, hclass, hx, hx₀, hbudget⟩ := hyp
  have : NeZero x := ⟨hx₀.ne'⟩
  set R := rowResidues S x T
  have hR : (0 : ZMod x) ∈ R := zero_mem_rowResidues S x T
  have hmiss : (n : ZMod x) ∉ sumFinset (fun _ : Fin 3 => R + R) := by
    have h6 := wordOmission S n x 6 (fun _ => T) hn hx hx₀
      (by simpa [Finset.sum_const, mul_comm] using hbudget)
    rw [A1.sumFinset_const] at h6
    rw [A1.sumFinset_const, nsmul_add, ← add_nsmul]
    exact h6
  obtain ⟨e, he, he₀, hpre, hap, -, hrank, hcard⟩ := kneserZModQuotient x 3 (fun _ => R + R)
    (by norm_num) (fun _ => ⟨0 + 0, Finset.add_mem_add hR hR⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  have hD : (R + R).image (ZMod.cast : ZMod x → ZMod e) =
      R.image (ZMod.cast : ZMod x → ZMod e) + R.image (ZMod.cast : ZMod x → ZMod e) := by
    rw [show (ZMod.cast : ZMod x → ZMod e) = ZMod.castHom he (ZMod e) from
      funext fun r => (ZMod.castHom_apply r).symm]
    exact Finset.image_add (f := ZMod.castHom he (ZMod e))
  set C := R.image (ZMod.cast : ZMod x → ZMod e)
  have h0C : (0 : ZMod e) ∈ C := Finset.mem_image.mpr ⟨0, hR, ZMod.cast_zero⟩
  have hsum : sumFinset (fun _ : Fin 3 => (R + R).image (ZMod.cast : ZMod x → ZMod e)) =
      3 • C + 3 • C := by
    rw [hD, A1.sumFinset_const, nsmul_add]
  have hmissC : (n : ZMod e) ∉ 3 • C + 3 • C := by
    have h := mt (hpre (n : ZMod x)).mpr hmiss
    rwa [ZMod.cast_natCast he n, hsum] at h
  -- The projection grows by Kneser's theorem in the aperiodic triple `3 C`.
  have hap3 : Aperiodic (sumFinset (fun _ : Fin 3 => C)) := by
    have h : Aperiodic (3 • C + 3 • C) := by simpa only [hsum] using hap
    rw [A1.sumFinset_const]
    exact Aperiodic.of_add h
  have hgrow := sum_card_le_of_aperiodic (k := 3) (by norm_num) (fun _ => C)
    (fun _ => ⟨0, h0C⟩) hap3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    A1.sumFinset_const] at hgrow
  -- The target is not in the class of zero, so `e ∤ 420` and `e ≥ 8`.
  have h8 : 8 ≤ e := by
    by_contra h
    have hsmall : ∀ k < 8, 0 < k → k ∣ 420 := by decide
    have hdvd : e ∣ 420 := hsmall e (not_le.mp h) he₀
    apply hmissC
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (hdvd.trans hclass)]
    simpa using Finset.add_mem_add (Finset.nsmul_mem_nsmul (n := 3) h0C)
      (Finset.nsmul_mem_nsmul (n := 3) h0C)
  have hhalf := halfWordZMod e n (3 • C) hmissC
  have hnEven : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 420).trans hclass)
  have hrank' := hrank (n : ZMod x) hmiss
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hD] at hrank'
  have hcard' := hcard 0
  simp only [hD] at hcard'
  refine ⟨e, fun _ _ _ _ _ => ⟨he₀, he, ?_, ?_⟩⟩
  · change 9 * C.card ≤ 2 * e
    rcases Nat.even_or_odd e with he' | he'
    · have := hhalf.2 he' hnEven
      omega
    · have := hhalf.1 he'
      omega
  · calc 3 * (R + R).card * e = 3 * ((R + R).card * e) := by ring
      _ ≤ 3 * ((C + C).card * x) := Nat.mul_le_mul_left _ hcard'
      _ = 3 * (C + C).card * x := by ring
      _ ≤ (e + 1) * x := Nat.mul_le_mul_right _ (by omega)

/-- Members through `T`, all at least `x`, whose residues modulo `x` project into `C` modulo
`e ∣ x`, number at most `|C| (T - x + e) / e`. -/
theorem mul_card_prefixMembers_le {S : AddSubmonoid ℕ} {x T e : ℕ} (he : e ∣ x) (hxT : x ≤ T)
    (hlo : ∀ z ∈ prefixMembers S T, x ≤ z) :
    e * (prefixMembers S T).card ≤
      ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card * (T - x + e) := by
  classical
  set X := prefixMembers S T
  set C := (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)
  have hmaps : Set.MapsTo (fun z : ℕ => (z : ZMod e)) X C := fun z hz => by
    obtain ⟨⟨-, hzT⟩, hzS⟩ := mem_prefixMembers.mp (Finset.mem_coe.mp hz)
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hzS hzT,
        ZMod.cast_natCast he z⟩)
  have hfiber (c : ZMod e) : e * (X.filter fun z : ℕ => (z : ZMod e) = c).card ≤ T - x + e := by
    have hF : ∀ z ∈ X.filter (fun z : ℕ => (z : ZMod e) = c), (x : ℤ) ≤ z ∧ (z : ℤ) ≤ T :=
      fun z hz => by
        obtain ⟨hzX, -⟩ := Finset.mem_filter.mp hz
        exact ⟨by exact_mod_cast hlo z hzX, by exact_mod_cast (mem_prefixMembers.mp hzX).1.2⟩
    have hmod : ∀ z ∈ X.filter (fun z : ℕ => (z : ZMod e) = c),
        ∀ z' ∈ X.filter (fun z : ℕ => (z : ZMod e) = c), z ≡ z' [MOD e] := fun z hz z' hz' =>
      (ZMod.natCast_eq_natCast_iff z z' e).mp
        ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
    have h := mul_card_le_of_modEq hF hmod
    rw [max_eq_right (by omega)] at h
    zify [hxT]
    linarith
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.mul_sum]
  calc ∑ c ∈ C, e * (X.filter fun z : ℕ => (z : ZMod e) = c).card ≤ ∑ _c ∈ C, (T - x + e) :=
        Finset.sum_le_sum fun c _ => hfiber c
    _ = C.card * (T - x + e) := by rw [Finset.sum_const, smul_eq_mul]

/-- The double of the members through `T`, all at least `x`, exceeds the double of their
residues modulo `x` by at most `2 T + 1 - 3 x`: its points below `3 x` have distinct
residues. -/
theorem card_add_prefixMembers_le {S : AddSubmonoid ℕ} {x T : ℕ}
    (hlo : ∀ z ∈ prefixMembers S T, x ≤ z) :
    (prefixMembers S T + prefixMembers S T).card ≤
      (rowResidues S x T + rowResidues S x T).card + (2 * T + 1 - 3 * x) := by
  classical
  set X := prefixMembers S T
  have hXX : ∀ z ∈ X + X, 2 * x ≤ z ∧ z ≤ 2 * T := fun z hz => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    have := hlo u hu
    have := hlo v hv
    have := (mem_prefixMembers.mp hu).1.2
    have := (mem_prefixMembers.mp hv).1.2
    omega
  have hlow : ((X + X).filter fun z => z < 3 * x).card ≤
      (rowResidues S x T + rowResidues S x T).card := by
    refine Finset.card_le_card_of_injOn (fun z : ℕ => (z : ZMod x)) (fun z hz => ?_)
      fun z hz z' hz' h => ?_
    · obtain ⟨hz, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨⟨-, huT⟩, huS⟩ := mem_prefixMembers.mp hu
      obtain ⟨⟨-, hvT⟩, hvS⟩ := mem_prefixMembers.mp hv
      simp only [Finset.mem_coe, Nat.cast_add]
      exact Finset.add_mem_add (natCast_mem_rowResidues huS huT)
        (natCast_mem_rowResidues hvS hvT)
    · obtain ⟨hzX, hz3⟩ : z ∈ X + X ∧ z < 3 * x := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      obtain ⟨hzX', hz3'⟩ : z' ∈ X + X ∧ z' < 3 * x :=
        Finset.mem_filter.mp (Finset.mem_coe.mp hz')
      have h₁ := (hXX z hzX).1
      have h₂ := (hXX z' hzX').1
      exact eq_of_mem_lastWindow (y := x) (T := 3 * x - 1) (mem_lastWindow.mpr ⟨by omega, by omega⟩)
        (mem_lastWindow.mpr ⟨by omega, by omega⟩) h
  have hhigh : ((X + X).filter fun z => ¬ z < 3 * x).card ≤ 2 * T + 1 - 3 * x := by
    have hsub : (X + X).filter (fun z => ¬ z < 3 * x) ⊆ Finset.Icc (3 * x) (2 * T) :=
      fun z hz => by
        obtain ⟨hzX, hz3⟩ : z ∈ X + X ∧ ¬ z < 3 * x := Finset.mem_filter.mp hz
        exact Finset.mem_Icc.mpr ⟨by omega, (hXX z hzX).2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
  have hsplit := Finset.card_filter_add_card_filter_not (s := X + X) (fun z => z < 3 * x)
  omega

/-- **The top of a prefix at integer cutoffs.** For cutoffs `E n ≤ t n` of scale `t` with
`P(t) > 0`, the greatest members `y n` of `S n ∩ [1, E n]` have a limiting scale `b ∈ [a, t]`,
and eventually the prefixes run from the least positive member to `y n`. -/
theorem prefixTop_of_cutoff (hP : StandingProfile U S P a) {E : ℕ → ℕ} {t : ℝ}
    (hE : ∀ n, (E n : ℝ) ≤ t * n) (hElim : Tendsto (fun n => (E n : ℝ) / n) U (𝓝 t))
    (hpos : 0 < P t) :
    ∃ (y : ℕ → ℕ) (b : ℝ), a ≤ b ∧ b ≤ t ∧ Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)) ∧
      Tendsto (fun n => ((prefixMembers (S n) (E n)).card : ℝ) / n) U (𝓝 (P t)) ∧
      ∀ᶠ n in U, leastPositive (S n) ∈ prefixMembers (S n) (E n) ∧
        y n ∈ prefixMembers (S n) (E n) ∧
        prefixMembers (S n) (E n) ⊆ Finset.Icc (leastPositive (S n)) (y n) := by
  classical
  let X (n : ℕ) := prefixMembers (S n) (E n)
  let x (n : ℕ) := leastPositive (S n)
  let y (n : ℕ) := if hn : (X n).Nonempty then (X n).max' hn else 0
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P t)) :=
    profileAlongCutoffs U S P hP.toIsProfile E t hElim
  have hXne : ∀ᶠ n in U, (X n).Nonempty := by
    filter_upwards [hXcard.eventually (lt_mem_nhds hpos)] with n hn
    by_contra h
    have he : (X n).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    simp [he] at hn
  have hXmin (n : ℕ) (hXn : (X n).Nonempty) :
      x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) := by
    simpa only [y, dite_eq_left hXn] using prefixMembers_extremes hXn
  have hyE (n : ℕ) (hXn : (X n).Nonempty) : y n ≤ E n :=
    (mem_prefixMembers.mp (hXmin n hXn).2.1).1.2
  have hnpos := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨b, -, hb, hbLim⟩ := boundedTendsto U (fun n => (y n : ℝ) / n) 0 t (by
    filter_upwards [hnpos, hXne] with n hn hXn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact ⟨by positivity, (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr (hyE n hXn)).trans (hE n))⟩)
  have hxy : ∀ᶠ n in U, x n ≤ y n := by
    filter_upwards [hXne] with n hn
    have hX := hXmin n hn
    exact (Finset.mem_Icc.mp (hX.2.2 hX.2.1)).1
  have hab : a ≤ b := le_of_tendsto_of_tendsto hP.scale hbLim (by
    filter_upwards [hxy] with n hn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg n))
  have hwLim : Tendsto (fun n => (((y n - x n : ℕ) : ℝ) / n)) U (𝓝 (b - a)) := by
    refine (hbLim.sub hP.scale).congr' ?_
    filter_upwards [hxy] with n hn
    rw [Nat.cast_sub hn, sub_div]
  exact ⟨y, b, hab, hb, hbLim, hwLim, hXcard, hXne.mono fun n hn => hXmin n hn⟩

/-- **The sixfold projected donor with a projection loss**. When `ε` bounds the excess width
of the double beyond one period, the donor has Lev type `(d, 1)` with `d ≤ 4` and span at most
`d (a/3 + ε - P(q))`. -/
theorem sixfoldDonorWithLoss (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) {q ε : ℝ} (hqa : a < q) (h6 : 6 * q ≤ 1 + a)
    (hε₀ : 0 ≤ ε) (hε : 2 * q - 3 * a ≤ ε)
    (h29 : 2 * (q - a) < 9 * P q) (h3 : a + 3 * ε < 9 * P q) (h5 : q - a < 5 * P q) :
    ∃ (y γ : ℕ → ℕ) (b : ℝ) (d : ℕ) (ρ : ZMod d), 1 ≤ d ∧ d ≤ 4 ∧ a ≤ b ∧ b ≤ q ∧
      d * P q ≤ b - a ∧ 3 * (b - a) + 3 * d * P q ≤ d * (a + 3 * ε) ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      Tendsto (fun n => ((d * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 2 * d * P q)) ∧
      (∀ᶠ n in U, y n ∈ S n ∧ (leastPositive (S n) : ZMod d) = ρ) ∧
      ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        h * leastPositive (S n) + d * γ n ≤ z → z + d * γ n ≤ h * y n → z ∈ S n := by
  classical
  have hl := hP.le_atTop
  have hx := leastPositive_actualPeriod hP ha
  set p := P q with hpdef
  have hp : 0 < p := by linarith
  -- Six equal slots at `q`.
  obtain ⟨W, hWle, hlim, hbud, horder, -⟩ := inwardTrim U S P (fun n => leastPositive (S n)) a
    (fun n => n) 1 6 (fun _ => q) hP.toIsProfile hx (tendsto_natCast_div_self hl)
    (by linarith) (fun _ => by linarith) (by simpa [Finset.sum_const, mul_comm] using h6)
  set T := W 0
  have hsame (i : Fin 6) (n : ℕ) : W i n = T n :=
    le_antisymm (horder i 0 le_rfl n) (horder 0 i le_rfl n)
  have hbud' : ∀ᶠ n in U, 6 * T n + 1 ≤ n + leastPositive (S n) := by
    filter_upwards [hbud] with n hb
    simpa only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hb
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 q) := hlim 0
  have hTle (n : ℕ) : (T n : ℝ) ≤ q * n := hWle 0 n
  -- The donor and its Lev block.
  obtain ⟨y, b, hab, hbq, hbLim, hwLim, hXcard, hext⟩ := prefixTop_of_cutoff hP hTle hT hp
  obtain ⟨d, j, ρ, hd, hj, -, -, hstep, hlo, -, hfill, hends⟩ :=
    levLimitingBlock U (fun n => prefixMembers (S n) (T n)) (fun n => leastPositive (S n)) y p a
      (b - a) hl hext hXcard hp hP.scale hwLim
  -- The quotient at each target.
  choose e he using fun n => doubled_quotient (S n) n (leastPositive (S n)) (T n)
  have hgood : ∀ᶠ n in U, 0 < n ∧ 0 < leastPositive (S n) ∧ 0 < e n ∧
      e n ∣ leastPositive (S n) ∧ leastPositive (S n) ≤ T n ∧
      9 * (prefixMembers (S n) (T n)).card ≤ 2 * (T n - leastPositive (S n) + e n) ∧
      3 * (rowResidues (S n) (leastPositive (S n)) (T n) +
        rowResidues (S n) (leastPositive (S n)) (T n)).card * e n ≤
        (e n + 1) * leastPositive (S n) := by
    filter_upwards [hl (eventually_gt_atTop 0), hx.mem, h420, hP.omits, hbud', hext]
      with n hn hxS h4 hnS hb hX
    have hx0 : 0 < leastPositive (S n) := (mem_prefixMembers.mp hX.1).1.1
    have hxT : leastPositive (S n) ≤ T n := (mem_prefixMembers.mp hX.1).1.2
    obtain ⟨he0, hdvd, hC, hRR⟩ := he n hnS h4 hxS hx0 hb
    have hmul := mul_card_prefixMembers_le hdvd hxT
      fun z hz => leastPositive_le_of_mem_prefixMembers hz
    refine ⟨hn, hx0, he0, hdvd, hxT, Nat.le_of_mul_le_mul_left ?_ he0, hRR⟩
    calc e n * (9 * (prefixMembers (S n) (T n)).card)
        = 9 * (e n * (prefixMembers (S n) (T n)).card) := by ring
      _ ≤ 9 * (((rowResidues (S n) (leastPositive (S n)) (T n)).image
            (ZMod.cast : ZMod (leastPositive (S n)) → ZMod (e n))).card *
            (T n - leastPositive (S n) + e n)) := Nat.mul_le_mul_left _ hmul
      _ = 9 * ((rowResidues (S n) (leastPositive (S n)) (T n)).image
            (ZMod.cast : ZMod (leastPositive (S n)) → ZMod (e n))).card *
            (T n - leastPositive (S n) + e n) := by ring
      _ ≤ 2 * e n * (T n - leastPositive (S n) + e n) := Nat.mul_le_mul_right _ hC
      _ = e n * (2 * (T n - leastPositive (S n) + e n)) := by ring
  -- The order has a limiting scale `η`, which a bounded donor class count makes positive.
  obtain ⟨η, hη0, -, hηLim⟩ := boundedTendsto U (fun n => (e n : ℝ) / n) 0 q (by
    filter_upwards [hgood] with n hn
    obtain ⟨hn0, hx0, -, hdvd, hxT, -, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : (e n : ℝ) ≤ T n := by exact_mod_cast (Nat.le_of_dvd hx0 hdvd).trans hxT
    exact ⟨by positivity, (div_le_iff₀ hn').mpr (hle.trans (hTle n))⟩)
  have hbdd : 9 * p ≤ 2 * (q - a + η) := by
    refine le_of_tendsto_of_tendsto (hXcard.const_mul 9)
      (((hT.sub hP.scale).add hηLim).const_mul 2) ?_
    filter_upwards [hgood] with n hn
    obtain ⟨hn0, -, -, -, hxT, h9, -⟩ := hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h9' : (9 * (prefixMembers (S n) (T n)).card : ℝ) ≤
        2 * ((T n : ℝ) - leastPositive (S n) + e n) := by
      have := (Nat.cast_le (α := ℝ)).mpr h9
      push_cast [Nat.cast_sub hxT] at this
      linarith
    have h := div_le_div_of_nonneg_right h9' hn'.le
    convert h using 1 <;> ring
  have hηpos : 0 < η := by
    rcases hη0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hbdd
      linarith
  -- An order of positive scale bounds the projected double by `a/3`.
  have hinv : Tendsto (fun n => 1 / (e n : ℝ)) U (𝓝 0) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left hl).div hηLim
      hηpos.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    exact div_div_div_cancel_right₀ (by exact_mod_cast hn.ne') 1 (e n : ℝ)
  have hgap : Tendsto (fun n => (((2 * T n + 1 - 3 * leastPositive (S n) : ℕ) : ℝ) / n)) U
      (𝓝 (max (2 * q - 3 * a) 0)) := by
    have h := ((((hT.const_mul 2).add ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mono_left
      hl)).sub (hP.scale.const_mul 3)).max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0)))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [natCast_sub_eq_max, ← max_div_div_right hn'.le, zero_div]
    congr 1
    push_cast
    ring
  obtain ⟨c, -, -, hc⟩ := boundedTendsto U
    (fun n => ((prefixMembers (S n) (T n) + prefixMembers (S n) (T n)).card : ℝ) / n) 0 3 (by
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      have hsub : prefixMembers (S n) (T n) + prefixMembers (S n) (T n) ⊆
          Finset.range (2 * T n + 1) := fun z hz => by
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
        have := (mem_prefixMembers.mp hu).1.2
        have := (mem_prefixMembers.mp hv).1.2
        exact Finset.mem_range.mpr (by omega)
      have hcard : ((prefixMembers (S n) (T n) + prefixMembers (S n) (T n)).card : ℝ) ≤
          2 * T n + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hqn := mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith)
        (show (0 : ℝ) ≤ n by linarith)
      refine ⟨by positivity, (div_le_iff₀ (by linarith)).mpr ?_⟩
      linarith [hTle n])
  have hgrowth : c ≤ a / 3 + ε := by
    have hup := ((hP.scale.div_const 3).add ((hP.scale.mul hinv).div_const 3)).add hgap
    rw [mul_zero, zero_div, add_zero] at hup
    refine (le_of_tendsto_of_tendsto hc hup ?_).trans (add_le_add le_rfl (max_le hε hε₀))
    filter_upwards [hgood] with n hn
    obtain ⟨hn0, hx0, he0, -, -, -, hRR⟩ := hn
    have hadd := card_add_prefixMembers_le (S := S n) (x := leastPositive (S n)) (T := T n)
      fun z hz => leastPositive_le_of_mem_prefixMembers hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have he' : (0 : ℝ) < e n := by exact_mod_cast he0
    have he'' : (e n : ℝ) ≠ 0 := he'.ne'
    have hRR' : 3 * ((rowResidues (S n) (leastPositive (S n)) (T n) +
        rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) * e n ≤
        (e n + 1) * leastPositive (S n) := by exact_mod_cast hRR
    have hadd' : ((prefixMembers (S n) (T n) + prefixMembers (S n) (T n)).card : ℝ) ≤
        (rowResidues (S n) (leastPositive (S n)) (T n) +
          rowResidues (S n) (leastPositive (S n)) (T n)).card +
        ((2 * T n + 1 - 3 * leastPositive (S n) : ℕ) : ℝ) := by exact_mod_cast hadd
    have hRR'' : ((rowResidues (S n) (leastPositive (S n)) (T n) +
        rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) ≤
        (leastPositive (S n) : ℝ) / 3 + (leastPositive (S n) : ℝ) * (1 / e n) / 3 := by
      rw [← sub_nonneg]
      have heq : (leastPositive (S n) : ℝ) / 3 + (leastPositive (S n) : ℝ) * (1 / e n) / 3 -
          ((rowResidues (S n) (leastPositive (S n)) (T n) +
            rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) =
          ((e n + 1) * leastPositive (S n) - 3 * ((rowResidues (S n) (leastPositive (S n)) (T n) +
            rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) * e n) / (3 * e n) := by
        field_simp
      rw [heq]
      exact div_nonneg (by linarith) (by positivity)
    have h := div_le_div_of_nonneg_right (hadd'.trans (add_le_add hRR'' le_rfl)) hn'.le
    convert h using 1
    ring
  -- Freiman's theorem fixes the Lev type.
  have hfr := limitingFreiman U (fun n => prefixMembers (S n) (T n)) d p (b - a) c
    (fun n => leastPositive (S n)) y (by
      filter_upwards [hext, hstep] with n hn hn'
      exact ⟨hn.1, hn.2.1, hn.2.2, hn'.1⟩) hd hl hXcard hp hwLim hc
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hw : p + (b - a) / d ≤ a / 3 + ε := by
    rcases min_le_iff.mp (hfr.trans hgrowth) with h | h
    · linarith
    · exact h
  have hw' : 3 * (b - a) + 3 * d * p ≤ d * (a + 3 * ε) := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < d)).mp
      (show (b - a) / d ≤ a / 3 + ε - p by linarith)
    linarith
  have hj1 : j = 1 := by
    by_contra hne
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    have := mul_le_mul_of_nonneg_left hj2 (by positivity : (0 : ℝ) ≤ d * p)
    nlinarith [mul_pos (by linarith : (0 : ℝ) < d) (by linarith : 0 < 9 * p - a - 3 * ε)]
  subst hj1
  simp only [Nat.cast_one, mul_one] at hlo
  have hd4 : d ≤ 4 := by
    by_contra hne
    have h5' : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by omega)
    nlinarith [mul_le_mul_of_nonneg_right h5' hp.le]
  have hdγ := (hends 0).1
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, mul_one, one_mul,
    one_add_one_eq_two] at hdγ
  refine ⟨y, fun n => levEndpoint ((y n - leastPositive (S n)) / d)
    (prefixMembers (S n) (T n)).card, b, d, ρ, hd, hd4, hab, hbq, hlo, hw', hbLim, hdγ, ?_,
    fun h hh => ?_⟩
  · filter_upwards [hext, hstep] with n hn hT
    exact ⟨(mem_prefixMembers.mp hn.2.1).2, hT.2.2⟩
  · filter_upwards [hfill h (by omega)] with n hn z hz hA hZ
    exact mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) (hn z hz hA hZ)

/-- The sixfold donor whose ordinary double fits in one period. -/
theorem sixfoldDonor (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {q : ℝ} (hqa : a < q) (h6 : 6 * q ≤ 1 + a) (h2q : 2 * q ≤ 3 * a)
    (h29 : 2 * (q - a) < 9 * P q) (h3 : a < 9 * P q) (h5 : q - a < 5 * P q) :
    ∃ (y γ : ℕ → ℕ) (b : ℝ) (d : ℕ) (ρ : ZMod d), 1 ≤ d ∧ d ≤ 4 ∧ a ≤ b ∧ b ≤ q ∧
      d * P q ≤ b - a ∧ 3 * (b - a) + 3 * d * P q ≤ d * a ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      Tendsto (fun n => ((d * γ n : ℕ) : ℝ) / n) U (𝓝 (2 * (b - a) - 2 * d * P q)) ∧
      (∀ᶠ n in U, y n ∈ S n ∧ (leastPositive (S n) : ZMod d) = ρ) ∧
      ∀ h : ℕ, 2 ≤ h → ∀ᶠ n in U, ∀ z : ℕ, (z : ZMod d) = h * ρ →
        h * leastPositive (S n) + d * γ n ≤ z → z + d * γ n ≤ h * y n → z ∈ S n := by
  simpa only [mul_zero, add_zero] using
    sixfoldDonorWithLoss hP h420 ha (ε := 0) hqa h6 le_rfl (sub_nonpos.mpr h2q) h29
      (by simpa only [mul_zero, add_zero] using h3) h5

end Erdos361.Row6
