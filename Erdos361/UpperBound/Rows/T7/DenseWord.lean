module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Dense intervals and dense words

An interval `(u, v]` is dense at the density `ρ` when `P(v) - P(u) > ρ (v - u)`.

* Below a cutoff `L`, either the profile has slope at most `ρ` on every interval, or a dense
  interval ends strictly below `L` (`slopeUpTo_or_denseBelow`): a dense interval ending at `L`
  stays dense when its right end moves down a little, as `P` is `1`-Lipschitz.
* On multiples of `420`, a dense interval ending below `D` bounds every word within the budget
  `1 + Y` at an actual period of scale `Y` by `Y`, when three of its tops are at least `D` at
  `ρ = 3/8`, or four at `ρ = 5/18` (`denseWord_le`). Otherwise Kneser's theorem in the
  stabilizer quotient gives an index `e` that does not divide `420`, bounded since the word
  exceeds `Y`; each dense slot holds more than `ρ e` labels modulo `e`, and the rank sum
  `e + k - 2` leaves only `e ≤ 5` at `3/8` and `e ∈ {2, 3, 6, 7, 10, 14}` at `5/18`, all
  divisors of `420`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T7

open Shared
open OpenMathAgents (sumFinset)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A dense interval of density `ρ` ends strictly below `D`. -/
def DenseBelow (P : ℝ → ℝ) (ρ D : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v < D ∧ ρ * (v - u) < P v - P u

/-- The profile has slope at most `ρ` on every interval of `[0, L]`. -/
def SlopeUpTo (P : ℝ → ℝ) (ρ L : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ L → P v - P u ≤ ρ * (v - u)

/-- A dense interval below `D` is below every `D' ≥ D`. -/
theorem DenseBelow.mono {ρ D D' : ℝ} (h : DenseBelow P ρ D) (hD : D ≤ D') : DenseBelow P ρ D' :=
  let ⟨u, v, hu, huv, hv, hP⟩ := h
  ⟨u, v, hu, huv, hv.trans_le hD, hP⟩

/-- A dense interval is dense at every smaller density. -/
theorem DenseBelow.of_le {ρ ρ' D : ℝ} (h : DenseBelow P ρ D) (hρ : ρ' ≤ ρ) :
    DenseBelow P ρ' D :=
  let ⟨u, v, hu, huv, hv, hP⟩ := h
  ⟨u, v, hu, huv, hv, (mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr huv)).trans_lt hP⟩

/-- The slope bound up to `L` holds up to every `L' ≤ L`. -/
theorem SlopeUpTo.anti {ρ L L' : ℝ} (h : SlopeUpTo P ρ L) (hL : L' ≤ L) : SlopeUpTo P ρ L' :=
  fun u v hu huv hv => h u v hu huv (hv.trans hL)

/-- Below every cutoff `L` the profile has slope at most `ρ ∈ [0, 1]`, or a
dense interval ends strictly below `L`. -/
theorem slopeUpTo_or_denseBelow {l : Filter ℕ} [l.NeBot] (hP : IsProfile l S P) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (L : ℝ) : SlopeUpTo P ρ L ∨ DenseBelow P ρ L := by
  by_contra! h
  obtain ⟨hs, hd⟩ := h
  simp only [SlopeUpTo, not_forall, not_le] at hs
  obtain ⟨u, v, hu, huv, hvL, hexc⟩ := hs
  -- Move the right end down by half the excess.
  obtain ⟨η, hη⟩ : ∃ η, P v - P u - ρ * (v - u) = η := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  have hlip := profile_sub_le hP huv
  have hlip' := profile_sub_le hP (show v - η / 2 ≤ v by linarith)
  have hρη : 0 ≤ ρ * (η / 2) := by positivity
  have hρw : 0 ≤ ρ * (v - u) := mul_nonneg hρ (by linarith)
  have hexp : ρ * (v - η / 2 - u) = ρ * (v - u) - ρ * (η / 2) := by ring
  refine hd ⟨u, v - η / 2, hu, by linarith, by linarith, by linarith⟩

open Classical in
/-- The members of `S` in `(E₁, E₂]` meet at least `e |F| / (E₂ - E₁ + e)` labels modulo `e`. -/
theorem mul_card_le_labels (S : AddSubmonoid ℕ) {E₁ E₂ e : ℕ} (h : E₁ ≤ E₂) :
    e * ((Finset.Ioc E₁ E₂).filter (· ∈ S)).card ≤
      (((Finset.Ioc E₁ E₂).filter (· ∈ S)).image (fun z : ℕ => (z : ZMod e))).card *
        (E₂ - E₁ + e) := by
  classical
  set F := (Finset.Ioc E₁ E₂).filter (· ∈ S) with hF
  rw [Finset.card_eq_sum_card_image (fun z : ℕ => (z : ZMod e)) F, Finset.mul_sum]
  refine (Finset.sum_le_sum fun ℓ _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, smul_eq_mul]))
  have hz := mul_card_le_of_modEq (F := F.filter fun z => (z : ZMod e) = ℓ) (A := (E₁ : ℤ))
    (B := (E₂ : ℤ))
    (e := e) (fun z hz => by
      have := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      exact ⟨by exact_mod_cast this.1.le, by exact_mod_cast this.2⟩)
    fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' e).mp
      ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
  have hE : (E₁ : ℤ) ≤ E₂ := by exact_mod_cast h
  rw [max_eq_right (by linarith)] at hz
  have : ((e * (F.filter fun z : ℕ => (z : ZMod e) = ℓ).card : ℕ) : ℤ) ≤
      ((E₂ - E₁ + e : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h]
    linarith
  exact_mod_cast this

/-- The rank count of a dense word: `r` slots with more than `ρ e` labels each, `ρ = 3/8` with
`r = 3` or `ρ = 5/18` with `r = 4`, fit the rank sum `e + k - 2` only if `e` divides `420`. -/
private theorem dense_rank_false {e m r : ℕ} (he : 0 < e) (h420 : ¬ e ∣ 420)
    (hkey : r * (m - 1) + 2 ≤ e) (h : (m = 3 * e / 8 + 1 ∧ r = 3) ∨ (m = 5 * e / 18 + 1 ∧ r = 4)) :
    False := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : e ≤ 5 := by omega
    interval_cases e <;> omega
  · have : e ≤ 16 := by omega
    interval_cases e <;> omega

/-- **The dense word.** On multiples of `420`, take a dense interval ending below `D`, at the
density `3/8` with `r = 3` or at `5/18` with `r = 4`, and an actual period of scale `Y`. A
word of nonnegative cutoffs within the budget `1 + Y`, with at least `r` cutoffs at or above
`D`, has window masses at most `Y`. -/
theorem denseWord_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {y : ℕ → ℕ}
    {Y : ℝ} (hy : IsActualPeriod U S y Y) {ρ D : ℝ} {r : ℕ}
    (hρ : (ρ = 3 / 8 ∧ r = 3) ∨ (ρ = 5 / 18 ∧ r = 4)) (hD : DenseBelow P ρ D) {k : ℕ}
    (t : Fin k → ℝ) (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i ≤ 1 + Y)
    (hr : r ≤ ∑ i, if D ≤ t i then 1 else 0) :
    ∑ i, windowMass P Y (t i) ≤ Y := by
  classical
  have hl := hP.le_atTop
  have hY := hy.pos
  have hρ0 : 0 < ρ := by rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hr3 : 3 ≤ r := by rcases hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hk : 3 ≤ k := by
    have h₁ : ∑ i : Fin k, (if D ≤ t i then 1 else 0) ≤ ∑ _i : Fin k, 1 :=
      Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h₁
    omega
  obtain ⟨u, v, hu, huv, hvD, hdense⟩ := hD
  obtain ⟨η, hη⟩ : ∃ η, P v - P u - ρ * (v - u) = η := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  by_contra! hgt
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ i, windowMass P Y (t i) - Y = δ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hl (Eventually.of_forall fun n => by simp)
  -- Integer cutoffs within the budget.
  obtain ⟨T, hTle, hTlim, hbudget, -, hTZ⟩ := inwardTrim U S P y Y (fun n => n) 1 k t
    hP.toIsProfile hy hone (by linarith) ht hsum
  have hDsum : Tendsto (fun n => (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ)) / n) U
      (𝓝 (Y + δ)) := by
    rw [show Y + δ = ∑ i, windowMass P Y (t i) by linarith]
    simp only [Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => hTZ i
  -- The members of the dense interval, with their limit.
  have hFlim : Tendsto (fun n : ℕ => ((((Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊).filter (· ∈ S n)).card : ℕ)
      : ℝ) / n) U (𝓝 (P v - P u)) := by
    refine ((hP.tendsto v).sub (hP.tendsto u)).congr fun n => ?_
    simp only [prefixDensity]
    rw [semigroupPrefixCard_eq_add (S n) (Nat.floor_le_floor (by
      exact mul_le_mul_of_nonneg_right huv (Nat.cast_nonneg n))), Nat.cast_add, ← sub_div]
    ring
  -- The bound on the index, and the slack of the density at large targets.
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 4 * ((k : ℝ) - 2) * (Y + δ / 4) / δ = M := ⟨_, rfl⟩
  have hgood : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n ∧ 0 < y n ∧ y n ∈ S n ∧ n ∉ S n ∧ 420 ∣ n ∧
      ∑ i, T i n + 1 ≤ n + y n ∧
      (Y + δ / 2) * n < ∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) ∧
      (y n : ℝ) < (Y + δ / 4) * n ∧
      (ρ * (v - u) + η / 2) * n < (((Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊).filter (· ∈ S n)).card : ℝ) ∧
      ρ * (1 + M) < η / 2 * n ∧
      ∀ i, D ≤ t i → ⌊v * n⌋₊ ≤ T i n := by
    have hslot : ∀ᶠ n : ℕ in (U : Filter ℕ), ∀ i, D ≤ t i → ⌊v * n⌋₊ ≤ T i n := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : D ≤ t i
      · filter_upwards [(hTlim i).eventually (lt_mem_nhds (by linarith : v < t i)),
          hl (eventually_gt_atTop 0)] with n hn hn0
        intro _
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
        rw [lt_div_iff₀ hn'] at hn
        exact Nat.floor_le_of_le hn.le
      · exact Eventually.of_forall fun n h => absurd h hi
    have hlarge : ∀ᶠ n : ℕ in (U : Filter ℕ), ρ * (1 + M) < η / 2 * n := by
      filter_upwards [hl (eventually_gt_atTop ⌈2 * ρ * (1 + M) / η⌉₊)] with n hn
      have h₁ : 2 * ρ * (1 + M) / η < n :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
      rw [div_lt_iff₀ hη0] at h₁
      linarith
    filter_upwards [hl (eventually_gt_atTop 0), hy.tendsto.eventually (lt_mem_nhds hY), hy.mem,
      hP.omits, h420, hbudget,
      hDsum.eventually (lt_mem_nhds (by linarith : Y + δ / 2 < Y + δ)),
      hy.tendsto.eventually (gt_mem_nhds (by linarith : Y < Y + δ / 4)),
      hFlim.eventually (lt_mem_nhds (by linarith : ρ * (v - u) + η / 2 < P v - P u)),
      hlarge, hslot] with n hn hy0 hyS hnS h420n hb hDn hyn hFn hlg hsl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hy0' : 0 < y n := by
      rw [lt_div_iff₀ hn', zero_mul] at hy0
      exact_mod_cast hy0
    rw [lt_div_iff₀ hn'] at hDn hFn
    rw [div_lt_iff₀ hn'] at hyn
    exact ⟨hn, hy0', hyS, hnS, h420n, hb, hDn, hyn, hFn, hlg, hsl⟩
  obtain ⟨n, hn0, hy0, hyS, hnS, h420n, hb, hDn, hyn, hFn, hlg, hsl⟩ := hgood.exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have : NeZero (y n) := ⟨hy0.ne'⟩
  -- Word omission and Kneser's theorem in the stabilizer quotient.
  have hmiss := wordOmission (S n) n (y n) k (fun i => T i n) hnS hyS hy0 hb
  obtain ⟨e, hdvd, he0, hiff, -, -, hmissK, hDA⟩ := kneserZModQuotient (y n) k
    (fun i => rowResidues (S n) (y n) (T i n)) (by omega)
    (fun i => ⟨0, zero_mem_rowResidues _ _ _⟩)
  have hrank := hmissK _ hmiss
  obtain ⟨c, hc⟩ : ∃ c : Fin k → ℕ, ∀ i,
      c i = ((rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e)).card :=
    ⟨_, fun _ => rfl⟩
  have hrank' : ∑ i, c i + 2 ≤ e + k := by
    simp only [hc]
    exact hrank
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  -- The index does not divide `420`.
  have he420 : ¬ e ∣ 420 := by
    intro h
    apply hmiss
    rw [hiff, ZMod.cast_natCast hdvd, (ZMod.natCast_eq_zero_iff n e).mpr (h.trans h420n)]
    exact (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨0, fun i => Finset.mem_image.mpr
      ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩, by simp⟩
  -- The index is less than `M`.
  have heM : (e : ℝ) ≤ M := by
    have h₁ : (∑ i, (rowResidues (S n) (y n) (T i n)).card) * e ≤ (e + k - 2) * y n := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun i _ => hDA i).trans ?_
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have h₂ : (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ)) * e ≤ (e + k - 2) * y n := by
      have : ((∑ i, (rowResidues (S n) (y n) (T i n)).card : ℕ) : ℝ) * e ≤
          ((e + k - 2 : ℕ) : ℝ) * y n := by exact_mod_cast h₁
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h₃ : (e : ℝ) * (δ / 4 * n) ≤ ((k : ℝ) - 2) * ((Y + δ / 4) * n) := by
      have h₄ : (e : ℝ) * (δ / 4 * n) ≤ e * (∑ i, ((rowResidues (S n) (y n) (T i n)).card : ℝ) -
          y n) := mul_le_mul_of_nonneg_left (by linarith) he'.le
      have h₅ : ((k : ℝ) - 2) * y n ≤ ((k : ℝ) - 2) * ((Y + δ / 4) * n) :=
        mul_le_mul_of_nonneg_left hyn.le hk2
      linarith
    have h₆ : (e : ℝ) * (δ / 4) ≤ ((k : ℝ) - 2) * (Y + δ / 4) :=
      le_of_mul_le_mul_right (by linarith) hn'
    rw [← hM, le_div_iff₀ hδ0]
    linarith
  -- Each dense slot holds more than `ρ e` labels.
  have hdenseSlot (i : Fin k) (hi : D ≤ t i) : ρ * e < c i := by
    by_contra! hci
    have hsub : (((Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊).filter (· ∈ S n)).image
        (fun z : ℕ => (z : ZMod e))) ⊆
        (rowResidues (S n) (y n) (T i n)).image (ZMod.cast : ZMod (y n) → ZMod e) := by
      intro ℓ hℓ
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hℓ
      obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_image.mpr ⟨(z : ZMod (y n)),
        natCast_mem_rowResidues hzS ((Finset.mem_Ioc.mp hzI).2.trans (hsl i hi)),
        ZMod.cast_natCast hdvd z⟩
    have hle := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv hn'.le)
    have hcount := mul_card_le_labels (S n) (e := e) hle
    have hcountR : (e : ℝ) * (((Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊).filter (· ∈ S n)).card : ℝ) ≤
        c i * ((⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊ + e) := by
      have h₁ := (Nat.mul_le_mul_right (⌊v * n⌋₊ - ⌊u * n⌋₊ + e) (Finset.card_le_card hsub))
      have h₂ : ((e * ((Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊).filter (· ∈ S n)).card : ℕ) : ℝ) ≤
          ((c i * (⌊v * n⌋₊ - ⌊u * n⌋₊ + e) : ℕ) : ℝ) := by
        rw [hc]
        exact_mod_cast hcount.trans h₁
      push_cast [Nat.cast_sub hle] at h₂
      exact h₂
    have hfl₁ : (⌊v * n⌋₊ : ℝ) ≤ v * n := Nat.floor_le (mul_nonneg (hu.trans huv) hn'.le)
    have hfl₂ : u * n - 1 < (⌊u * n⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (u * n)
      linarith
    have hw : (⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊ + e ≤ (v - u) * n + 1 + M := by linarith
    have hw0 : (0 : ℝ) ≤ (⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊ + e := by
      have : (⌊u * n⌋₊ : ℝ) ≤ ⌊v * n⌋₊ := by exact_mod_cast hle
      linarith
    have h₁ : (e : ℝ) * (((Finset.Ioc ⌊u * n⌋₊ ⌊v * n⌋₊).filter (· ∈ S n)).card : ℝ) ≤
        e * (ρ * ((v - u) * n + 1 + M)) := by
      refine hcountR.trans ?_
      calc (c i : ℝ) * ((⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊ + e)
          ≤ ρ * e * ((⌊v * n⌋₊ : ℝ) - ⌊u * n⌋₊ + e) := mul_le_mul_of_nonneg_right hci hw0
        _ ≤ ρ * e * ((v - u) * n + 1 + M) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg hρ0.le he'.le)
        _ = e * (ρ * ((v - u) * n + 1 + M)) := by ring
    have h₂ := le_of_mul_le_mul_left h₁ he'
    linarith
  -- The rank sum.
  have hc1 (i : Fin k) : 1 ≤ c i := by
    rw [hc]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_image.mpr
      ⟨0, zero_mem_rowResidues _ _ _, ZMod.cast_zero⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (if ρ = 3 / 8 then 3 * e / 8 else 5 * e / 18) + 1 = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ Nat.le_add_left 1 _
  have hcm (i : Fin k) (hi : D ≤ t i) : m ≤ c i := by
    have h := hdenseSlot i hi
    rcases hρ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rw [ite_eq_left rfl] at hm
      have : (3 * e : ℝ) < 8 * c i := by linarith
      have : 3 * e < 8 * c i := by exact_mod_cast this
      omega
    · rw [ite_eq_right (by norm_num)] at hm
      have : (5 * e : ℝ) < 18 * c i := by linarith
      have : 5 * e < 18 * c i := by exact_mod_cast this
      omega
  have hsumc : ∑ i, (if D ≤ t i then m else 1) ≤ ∑ i, c i :=
    Finset.sum_le_sum fun i _ => by
      split_ifs with hi
      · exact hcm i hi
      · exact hc1 i
  have hsplit : ∑ i, (if D ≤ t i then m else 1) =
      (∑ i, if D ≤ t i then 1 else 0) * (m - 1) + k := by
    calc ∑ i, (if D ≤ t i then m else 1)
        = ∑ i, ((if D ≤ t i then 1 else 0) * (m - 1) + 1) :=
          Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        simp
  rw [hsplit] at hsumc
  have hD' := Nat.mul_le_mul_right (m - 1) hr
  have hkey : r * (m - 1) + 2 ≤ e := by
    generalize (∑ i, if D ≤ t i then 1 else 0) * (m - 1) = X at hsumc hD'
    generalize ∑ i, c i = C at hsumc hrank'
    omega
  refine dense_rank_false he0 he420 hkey ?_
  rcases hρ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left rfl] at hm
    exact Or.inl ⟨hm.symm, rfl⟩
  · rw [ite_eq_right (by norm_num)] at hm
    exact Or.inr ⟨hm.symm, rfl⟩

end Erdos361.T7
