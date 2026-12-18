module

public import Erdos361.UpperBound.Rows.Row0.HallDeficiency
public import Erdos361.UpperBound.Rows.Row0.OrderFloor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row0.HallFixedWidth
import Erdos361.UpperBound.Rows.Row0.HallMixedRanks
import Erdos361.UpperBound.Rows.Row0.HallOrder80
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # The mixed window of the Hall route

The mixed word has four full prefix slots and `h` copies of the prefix through slot `j`, with
the minimum as padding. Its stabilizer quotient either has order at least `256`, where
Kneser's bound packs the two window masses, or a fixed order `64 ≤ e < 256`, where the ranks
satisfy the mixed rank laws and the Hall width bounds the prefix. Orders at most `63`
contradict excess by the finite-order floor.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row0

/-- The rank laws of `mixed_ranks` for ranks `r₀` and `rⱼ` of the two prefixes at order `e`. -/
def MixedRanksHold (e h r₀ rⱼ : ℕ) : Prop :=
  1 ≤ rⱼ ∧ rⱼ ≤ r₀ ∧ 4 * r₀ + h * rⱼ ≤ e + h + 2 ∧ 4 * r₀ + (2 - e % 2) ≤ e + 2 ∧
    (Even h → 4 * r₀ + h * rⱼ + (2 - e % 2) ≤ e + h + 2)

/-- The Hall deficiency of the mixed row: three in the critical order-eighty case, and the
generic rectangle cap otherwise. -/
def mixedDeficiency (e h r₀ rⱼ : ℕ) : ℕ :=
  if e = 80 ∧ r₀ = 19 ∧ 4 * r₀ + h * rⱼ = e + h + 2 then 3 else hallRectangleCap e r₀ - r₀

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- Every multiple of a set containing zero contains zero. -/
private theorem zero_mem_nsmul {G : Type} [AddCommGroup G] [DecidableEq G]
    {C : Finset G} (hC : (0 : G) ∈ C) (m : ℕ) : (0 : G) ∈ m • C := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    exact Finset.mem_add.mpr ⟨0, ih, 0, hC, zero_add 0⟩

/-- Reducing the residues modulo `x` to a divisor `e` gives the residues modulo `e`. -/
theorem image_cast_rowResidues {S : AddSubmonoid ℕ} {x e : ℕ} (hex : e ∣ x) (E : ℕ) :
    (rowResidues S x E).image (ZMod.cast : ZMod x → ZMod e) = rowResidues S e E := by
  classical
  unfold rowResidues
  rw [Finset.image_image]
  exact Finset.image_congr fun z _ => ZMod.cast_natCast hex z

/-- The mixed word's stabilizer quotient at one target: its order divides the minimum, the word
of prefix labels is aperiodic and omits the target, Kneser bounds the ranks, and each slot has at
most its rank times `x / e` residues. -/
theorem mixedWord_quotient {S : AddSubmonoid ℕ} {n x E₀ Eⱼ h : ℕ} (hxS : x ∈ S) (hx : 0 < x)
    (hn : n ∉ S) (hh : 1 ≤ h) (hbudget : 4 * E₀ + h * Eⱼ + 1 ≤ n + x) :
    ∃ e : ℕ, 0 < e ∧ e ∣ x ∧
      Aperiodic ((4 : ℕ) • rowResidues S e E₀ + h • rowResidues S e Eⱼ) ∧
      (n : ZMod e) ∉ (4 : ℕ) • rowResidues S e E₀ + h • rowResidues S e Eⱼ ∧
      4 * (rowResidues S e E₀).card + h * (rowResidues S e Eⱼ).card ≤ e + h + 2 ∧
      (rowResidues S x E₀).card * e ≤ (rowResidues S e E₀).card * x ∧
      (rowResidues S x Eⱼ).card * e ≤ (rowResidues S e Eⱼ).card * x := by
  classical
  let _ : NeZero x := ⟨hx.ne'⟩
  let T : Fin (4 + h) → ℕ := Fin.append (fun _ : Fin 4 => E₀) (fun _ : Fin h => Eⱼ)
  let R := fun i => rowResidues S x (T i)
  have hT : ∑ i, T i = 4 * E₀ + h * Eⱼ := by
    simp [T, Fin.sum_univ_add]
  have hmiss := Shared.wordOmission S n x _ T hn hxS hx (by rw [hT]; exact hbudget)
  obtain ⟨e, hex, he, hpre, haper, -, hrank, hsize⟩ :=
    Shared.kneserZModQuotient x _ R (by omega) (fun i => ⟨0, zero_mem_rowResidues S x (T i)⟩)
  have hword : sumFinset (fun i => (R i).image (ZMod.cast : ZMod x → ZMod e)) =
      (4 : ℕ) • rowResidues S e E₀ + h • rowResidues S e Eⱼ := by
    rw [sumFinset_eq_sum, Fin.sum_univ_add]
    simp [R, T, Fin.append_left, Fin.append_right, image_cast_rowResidues hex]
  have hcards : ∑ i, ((R i).image (ZMod.cast : ZMod x → ZMod e)).card =
      4 * (rowResidues S e E₀).card + h * (rowResidues S e Eⱼ).card := by
    rw [Fin.sum_univ_add]
    simp [R, T, Fin.append_left, Fin.append_right, image_cast_rowResidues hex]
  have htarget : (n : ZMod e) ∉ (4 : ℕ) • rowResidues S e E₀ + h • rowResidues S e Eⱼ := by
    rw [← hword, ← ZMod.cast_natCast hex n]
    exact fun h' => hmiss ((hpre _).mpr h')
  have hsum := hrank _ hmiss
  rw [hcards] at hsum
  have h₀ := hsize (Fin.castAdd h ⟨0, by omega⟩)
  have hⱼ := hsize (Fin.natAdd 4 ⟨0, hh⟩)
  simp only [R, T, Fin.append_left, Fin.append_right, image_cast_rowResidues hex] at h₀ hⱼ
  exact ⟨e, he, hex, hword ▸ haper, htarget, by omega, h₀, hⱼ⟩

/-- **Mixed window bound.** For the word of four full prefix slots and `h` copies of slot `j`
within the budget `1 + a`, either Kneser packs the two window masses at order at least `256`, or
the actual quotient has a fixed order `64 ≤ e < 256` not dividing `60060`. There the ranks obey
the mixed rank laws, each window has at most its rank share, and the Hall width bounds the
prefix with the mixed deficiency. -/
theorem mixed_window_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {j h : ℕ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hexcess : 1 / 30 < P (7 / 30))
    (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45) (hh : 1 ≤ h) (hslot : (j : ℝ) * a ≤ 7 / 30)
    (hbudget : 4 * (7 / 30) + h * (7 / 30 - j * a) ≤ 1 + a) :
    4 * windowMass P a (7 / 30) + h * windowMass P a (7 / 30 - j * a) ≤
        (1 + ((h : ℝ) + 2) / 256) * a ∨
      ∃ e r₀ rⱼ : ℕ, 64 ≤ e ∧ e < 256 ∧ ¬ e ∣ 60060 ∧ MixedRanksHold e h r₀ rⱼ ∧
        windowMass P a (7 / 30) ≤ (r₀ : ℝ) / e * a ∧
        windowMass P a (7 / 30 - j * a) ≤ (rⱼ : ℝ) / e * a ∧
        2 * (e * P (7 / 30)) ≤ r₀ * (7 / 30) + mixedDeficiency e h r₀ rⱼ * (7 / 30 - 2 * a) := by
  classical
  have ha : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha
  let x := fun n => leastPositive (S n)
  let E₀ := fun n : ℕ => ⌊(7 / 30 : ℝ) * n⌋₊
  have hE₀le (n : ℕ) : 4 * E₀ n ≤ n := by
    have hfl := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 30) (Nat.cast_nonneg n))
    have hcast : ((4 * E₀ n : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast hcast
  have hE₀lim : Tendsto (fun n => (E₀ n : ℝ) / n) U (𝓝 (7 / 30)) :=
    Shared.tendsto_div_of_abs_sub_le hP.le_atTop
      (Eventually.of_forall fun n => Shared.abs_floor_sub_le (by norm_num) n)
  let τ : ℕ → ℕ := fun n => n - 4 * E₀ n
  have hτ : Tendsto (fun n => (τ n : ℝ) / n) U (𝓝 (1 - 4 * (7 / 30))) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 8) hP.le_atTop
    refine Eventually.of_forall fun n => ?_
    have hfl := Shared.abs_floor_sub_le (α := 7 / 30) (by norm_num) n
    simp only [τ, Nat.cast_sub (hE₀le n)]
    push_cast
    rw [abs_le] at hfl ⊢
    constructor <;> linarith [hfl.1, hfl.2]
  -- Trim the `h` copies of slot `j` against the reflected budget of the four full slots.
  let t : Fin h → ℝ := fun _ => 7 / 30 - j * a
  obtain ⟨T, hTle, -, hTsum, hTmono, hTmass⟩ := Shared.inwardTrim U S P x a τ
    (1 - 4 * (7 / 30)) h t hP.toIsProfile hy hτ (by linarith) (fun _ => by simp [t]; linarith)
    (by simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith)
  let i₀ : Fin h := ⟨0, hh⟩
  let Eⱼ := T i₀
  have hTeq (i : Fin h) (n : ℕ) : T i n = Eⱼ n :=
    le_antisymm (hTmono i i₀ le_rfl n) (hTmono i₀ i le_rfl n)
  have hEⱼle (n : ℕ) : Eⱼ n ≤ E₀ n := by
    apply Nat.le_floor
    have h' := hTle i₀ n
    have hj : 0 ≤ (j : ℝ) * a * n := by positivity
    simp only [t] at h'
    nlinarith
  have hmass₀ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hy E₀ _ hE₀lim
  have hmassⱼ : Tendsto (fun n => ((rowResidues (S n) (x n) (Eⱼ n)).card : ℝ) / n) U
      (𝓝 (windowMass P a (7 / 30 - j * a))) := hTmass i₀
  let Good := fun (e n : ℕ) => 0 < e ∧ e ∣ x n ∧
    Aperiodic ((4 : ℕ) • rowResidues (S n) e (E₀ n) + h • rowResidues (S n) e (Eⱼ n)) ∧
    (n : ZMod e) ∉ (4 : ℕ) • rowResidues (S n) e (E₀ n) + h • rowResidues (S n) e (Eⱼ n) ∧
    4 * (rowResidues (S n) e (E₀ n)).card + h * (rowResidues (S n) e (Eⱼ n)).card ≤ e + h + 2 ∧
    (rowResidues (S n) (x n) (E₀ n)).card * e ≤ (rowResidues (S n) e (E₀ n)).card * x n ∧
    (rowResidues (S n) (x n) (Eⱼ n)).card * e ≤ (rowResidues (S n) e (Eⱼ n)).card * x n
  have hgood : ∀ᶠ n in U, ∃ e, Good e n := by
    filter_upwards [hP.omits, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos), hTsum]
      with n hno hxn hxpos hsum
    change 0 < (x n : ℝ) / n at hxpos
    have hx0 : 0 < x n := by
      by_contra h'
      rw [Nat.eq_zero_of_not_pos h', Nat.cast_zero, zero_div] at hxpos
      exact lt_irrefl _ hxpos
    have hsum' : ∑ i, T i n = h * Eⱼ n := by
      simp only [hTeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum'] at hsum
    have := hE₀le n
    exact mixedWord_quotient hxn hx0 hno hh (by simp only [τ] at hsum; omega)
  have hsplit : ∀ᶠ n in U, (∃ e, 256 ≤ e ∧ Good e n) ∨ ∃ e ∈ Set.Iio 256, Good e n :=
    hgood.mono fun n ⟨e, he⟩ => by
      by_cases h' : 256 ≤ e
      · exact Or.inl ⟨e, h', he⟩
      · exact Or.inr ⟨e, Set.mem_Iio.mpr (not_le.mp h'), he⟩
  rcases Ultrafilter.eventually_or.mp hsplit with hlarge | hsmall
  · -- At order at least `256` every target packs the four full slots and the `h` short slots.
    left
    have hle : ∀ᶠ n in U, 4 * (((rowResidues (S n) (x n) (E₀ n)).card : ℝ) / n) +
        h * (((rowResidues (S n) (x n) (Eⱼ n)).card : ℝ) / n) ≤
          (1 + ((h : ℝ) + 2) / 256) * ((x n : ℝ) / n) := by
      filter_upwards [hlarge, hP.le_atTop (eventually_gt_atTop 0)] with n ⟨e, he, _, _, _, _,
        hrank, hc₀, hcⱼ⟩ hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      set c₀ := (rowResidues (S n) (x n) (E₀ n)).card
      set cⱼ := (rowResidues (S n) (x n) (Eⱼ n)).card
      have hmul : ((4 * c₀ + h * cⱼ : ℕ) : ℝ) * e ≤ ((e + h + 2 : ℕ) : ℝ) * x n := by
        have hnat : (4 * c₀ + h * cⱼ) * e ≤ (e + h + 2) * x n := by
          calc
            _ = 4 * (c₀ * e) + h * (cⱼ * e) := by ring
            _ ≤ 4 * ((rowResidues (S n) e (E₀ n)).card * x n) +
                h * ((rowResidues (S n) e (Eⱼ n)).card * x n) :=
              Nat.add_le_add (Nat.mul_le_mul_left 4 hc₀) (Nat.mul_le_mul_left h hcⱼ)
            _ = (4 * (rowResidues (S n) e (E₀ n)).card +
                h * (rowResidues (S n) e (Eⱼ n)).card) * x n := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ hrank
        exact_mod_cast hnat
      push_cast at hmul
      have he' : (256 : ℝ) ≤ e := by exact_mod_cast he
      have hh' : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      have hx' : (0 : ℝ) ≤ x n := Nat.cast_nonneg _
      have hc : 4 * (c₀ : ℝ) + h * cⱼ ≤ (1 + ((h : ℝ) + 2) / 256) * x n := by
        rcases le_or_gt (4 * (c₀ : ℝ) + h * cⱼ) (x n) with hle | hgt
        · nlinarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr he')]
      calc
        _ = (4 * (c₀ : ℝ) + h * cⱼ) / n := by ring
        _ ≤ (1 + ((h : ℝ) + 2) / 256) * x n / n := div_le_div_of_nonneg_right hc hn'.le
        _ = _ := by ring
    have hlim := le_of_tendsto_of_tendsto ((hmass₀.const_mul 4).add (hmassⱼ.const_mul (h : ℝ)))
      (hy.tendsto.const_mul _) hle
    exact hlim
  -- A fixed order below `256` with fixed labels and target.
  obtain ⟨e, he256, hfixed⟩ :=
    (Ultrafilter.eventually_exists_mem_iff (f := U) (Set.finite_Iio 256)).mp hsmall
  obtain ⟨n₀, hn₀⟩ := hfixed.exists
  let _ : NeZero e := ⟨hn₀.1.ne'⟩
  have hlabels : ∀ᶠ n in U, ∃ C D : Finset (ZMod e),
      rowResidues (S n) e (E₀ n) = C ∧ rowResidues (S n) e (Eⱼ n) = D :=
    Eventually.of_forall fun n => ⟨_, _, rfl, rfl⟩
  obtain ⟨C₀, hC₀⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hlabels
  obtain ⟨Cⱼ, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hC₀
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  obtain ⟨n₁, hgood₁, hC₁, hb₁, hdiv₁⟩ := (hfixed.and (hC.and (hb.and hdiv))).exists
  obtain ⟨-, -, hap, hmiss, -, -, -⟩ := hgood₁
  rw [hC₁.1, hC₁.2] at hap hmiss
  have hzeroⱼ : (0 : ZMod e) ∈ Cⱼ := hC₁.2 ▸ zero_mem_rowResidues (S n₁) e (Eⱼ n₁)
  have hsub : Cⱼ ⊆ C₀ := hC₁.1 ▸ hC₁.2 ▸ rowResidues_mono (S n₁) e (hEⱼle n₁)
  have hfour : (4 : ℕ) • C₀ = (C₀ + C₀) + (C₀ + C₀) := by
    change (2 + 2 : ℕ) • C₀ = _
    rw [add_nsmul, two_nsmul]
  have hap₄ : Aperiodic ((C₀ + C₀) + (C₀ + C₀)) := by
    rw [← hfour]
    exact Shared.Aperiodic.of_add hap
  have hmiss₄ : b ∉ (C₀ + C₀) + (C₀ + C₀) := by
    rw [← hfour, ← hb₁]
    exact fun hmem => hmiss (Finset.mem_add.mpr ⟨_, hmem, 0, zero_mem_nsmul hzeroⱼ h, add_zero _⟩)
  have hndvd : ¬ e ∣ 60060 := by
    intro hd
    apply hmiss
    rw [(ZMod.natCast_eq_zero_iff n₁ e).mpr (hd.trans hdiv₁)]
    exact Finset.mem_add.mpr ⟨0, zero_mem_nsmul (hsub hzeroⱼ) 4, 0, zero_mem_nsmul hzeroⱼ h,
      add_zero _⟩
  by_cases he63 : e ≤ 63
  · exfalso
    have hcap := orderFloor (A := C₀) (b := b) hP hdiv (by linarith) (by linarith) he63
      (by
        filter_upwards [hfixed, hC, hb] with n hgood hCn hbn
        exact ⟨hgood.2.1, hbn, hCn.1⟩)
      hap₄ hmiss₄
    linarith
  right
  have hEven : Even n₁ := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 60060).trans hdiv₁)
  obtain ⟨hapD, hrj, hrank, hhalf, heven, hequal⟩ := mixed_ranks hEven hzeroⱼ hsub hap hmiss
  have hrank₁ : 1 ≤ Cⱼ.card := Finset.card_pos.mpr ⟨0, hzeroⱼ⟩
  have hrankBound (E : ℕ → ℕ) (C : Finset (ZMod e)) (t : ℝ)
      (hmass : Tendsto (fun n => ((rowResidues (S n) (x n) (E n)).card : ℝ) / n) U
        (𝓝 (windowMass P a t)))
      (hcard : ∀ᶠ n in U, (rowResidues (S n) (x n) (E n)).card * e ≤ C.card * x n) :
      windowMass P a t ≤ (C.card : ℝ) / e * a := by
    have he' : (0 : ℝ) < e := by exact_mod_cast hn₀.1
    apply le_of_tendsto_of_tendsto hmass (hy.tendsto.const_mul ((C.card : ℝ) / e))
    filter_upwards [hcard] with n hn
    have hreal : ((rowResidues (S n) (x n) (E n)).card : ℝ) * e ≤ C.card * x n := by
      exact_mod_cast hn
    have h' : ((rowResidues (S n) (x n) (E n)).card : ℝ) ≤ (C.card : ℝ) / e * x n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he']
      linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg n)
  have hp₀ := hrankBound E₀ C₀ (7 / 30) hmass₀ (by
    filter_upwards [hfixed, hC] with n hg hCn
    rw [← hCn.1]
    exact hg.2.2.2.2.2.1)
  have hpⱼ := hrankBound Eⱼ Cⱼ _ hmassⱼ (by
    filter_upwards [hfixed, hC] with n hg hCn
    rw [← hCn.2]
    exact hg.2.2.2.2.2.2)
  obtain ⟨μ, lam, hlp⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) e
  have hwidth := fixed_order_hall_width (C := C₀) (d := mixedDeficiency e h C₀.card Cⱼ.card) hP
    ha.le (by linarith) hlp
    (by
      filter_upwards [hC] with n hCn z hz hzS
      rw [← hCn.1]
      unfold rowResidues
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hz), hzS⟩, rfl⟩)
    (by
      intro X Y hX hY hXY
      unfold mixedDeficiency
      split_ifs with hcrit
      · obtain ⟨rfl, hr, heq⟩ := hcrit
        have hD := hequal heq
        have hmod : 10 ∣ b.val := by
          rw [← hb₁, ZMod.val_natCast]
          omega
        have h22 := order80_rectangle (hsub hzeroⱼ) hr (by rw [hD, hr]) hapD hmiss₄ hmod hX hY hXY
        omega
      · have hcapb := hallRect_card_bound (Shared.Aperiodic.of_add hapD) hX hY hXY
        rw [ZMod.card] at hcapb
        have hmin : C₀.card + 1 ≤ hallRectangleCap e C₀.card := le_max_left _ _
        omega)
  exact ⟨e, C₀.card, Cⱼ.card, by omega, Set.mem_Iio.mp he256, hndvd,
    ⟨hrank₁, hrj, hrank, hhalf, heven⟩, hp₀, hpⱼ, hwidth⟩

end Erdos361.Row0
