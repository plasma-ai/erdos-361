module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.Certificates.Row20FourSlots.Ranks
import Erdos361.UpperBound.Anchors.A16.Labels
import Erdos361.UpperBound.Anchors.A16.Top
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.T6.PrimePowerTriples
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A strict gap for bounded four-slot quotients

The rank certificate bounds both endpoint numerators by 330e.
Equality would force the smaller image size to be divisible by 55
or 11, impossible for orders below 25. The resulting uniform gap
lets the four-slot occupancy bound apply at the benchmark itself.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared Row20

private theorem two_band_quarter_score {a : ℝ} {e r q : ℕ} (hal : 3 / 28 ≤ a) (har : a ≤ 71 / 560)
    (he : 0 < e) (hclass : ¬ e ∣ 420) (hq : 0 < q) (hnested : q ≤ r)
    (hrank : 3 * r + q ≤ e + 2) (hnine : e = 9 → r ≤ 2) :
    ((r : ℝ) * a + (q : ℝ) * (anchor - 2 * a)) / e ≤ benchmark - 1 / 200000 := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hc : 3 * (r : ℝ) + q ≤ e + 2 := by exact_mod_cast hrank
  have hn : (q : ℝ) ≤ r := by exact_mod_cast hnested
  suffices hEnds : ∀ b : ℝ, b = 3 / 28 ∨ b = 71 / 560 →
      (r : ℝ) * b + (q : ℝ) * (anchor - 2 * b) ≤ (benchmark - 1 / 200000) * e by
    apply (div_le_iff₀ he').mpr
    by_cases hs : (r : ℝ) ≤ 2 * q
    · have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs)
        (sub_nonneg.mpr hal)
      linarith only [hm, hEnds (3 / 28) (Or.inl rfl)]
    · have hm := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr har)
      linarith only [hm, hEnds (71 / 560) (Or.inr rfl)]
  intro b hb
  by_cases hsmall : e < 25
  · obtain ⟨hL, hR⟩ := Certificates.Row20FourSlots.rankEndpoints hsmall hclass hq hnested hrank hnine
    have hL' : 660 * (r : ℝ) + 522 * q + 1 ≤ 330 * e := by
      exact_mod_cast (show 660 * r + 522 * q + 1 ≤ 330 * e by omega)
    have hR' : 781 * (r : ℝ) + 280 * q + 1 ≤ 330 * e := by
      exact_mod_cast (show 781 * r + 280 * q + 1 ≤ 330 * e by omega)
    have h₀ : (e : ℝ) < 25 := by exact_mod_cast hsmall
    rcases hb with rfl | rfl <;> norm_num [anchor, benchmark] <;> linarith
  · have he25 : (25 : ℝ) ≤ e := by exact_mod_cast (le_of_not_gt hsmall)
    rcases hb with rfl | rfl <;> norm_num [anchor, benchmark] <;>
      linarith only [hc, hn, he25, show (0 : ℝ) ≤ q by positivity]

/-- Either bounded quotient ranks bound the four-slot prefix, up to a bounded endpoint
error, or the weighted occupancy has the large-quotient bound. -/
private theorem two_band_quarter_budget {F : AddSubmonoid ℕ} {n x T K D : ℕ} {a η : ℝ}
    (hal : 3 / 28 ≤ a) (har : a ≤ 71 / 560) (hη : 0 ≤ η) (hD : 0 < D)
    (hn : n ∉ F) (hclass : 420 ∣ n) (hx : x = leastPositive F) (hx₀ : 0 < x)
    (hK : x ≤ K) (hKT : K ≤ T) (hbud : 3 * T + K + 1 ≤ n + x)
    (hxHi : (x : ℝ) ≤ (a + η) * n) (hWidth : (K : ℝ) - x ≤ (anchor - 2 * a + η) * n) :
    ((rowResidues F x T).card : ℝ) + semigroupPrefixCard F K ≤ (benchmark - 1 / 200000 + 2 * η) * n + D ∨
      3 * ((rowResidues F x T).card : ℝ) + (rowResidues F x K).card ≤
        (1 + 2 / (D : ℝ)) * x := by
  classical
  have : NeZero x := ⟨hx₀.ne'⟩
  have hxF : x ∈ F := hx ▸ Row2.leastPositive_mem (hx ▸ hx₀)
  let W : Fin 4 → ℕ := ![T, T, T, K]
  let R : Fin 4 → Finset (ZMod x) := fun i => rowResidues F x (W i)
  have hR (i : Fin 4) : 0 ∈ R i := zero_mem_rowResidues F x (W i)
  have hmiss : (n : ZMod x) ∉ sumFinset R := by
    apply wordOmission F n x 4 W hn hxF hx₀
    rw [Fin.sum_univ_four]
    change T + T + T + K + 1 ≤ n + x
    omega
  obtain ⟨e, hex, he₀, hpull, -, -, hrank, hsize⟩ :=
    kneserZModQuotient x 4 R (by decide) (fun i => ⟨0, hR i⟩)
  have : NeZero e := ⟨he₀.ne'⟩
  let A := (rowResidues F x T).image (ZMod.cast : ZMod x → ZMod e)
  let B := (rowResidues F x K).image (ZMod.cast : ZMod x → ZMod e)
  have hz (i : Fin 4) : (0 : ZMod e) ∈ (R i).image (ZMod.cast : ZMod x → ZMod e) :=
    Finset.mem_image.mpr ⟨0, hR i, by simp⟩
  have hzB : (0 : ZMod e) ∈ B := hz 3
  have homer := mt (hpull (n : ZMod x)).mpr hmiss
  rw [ZMod.cast_natCast hex] at homer
  have hnot : ¬ e ∣ 420 := by
    intro he
    rw [(ZMod.natCast_eq_zero_iff n e).mpr (he.trans hclass)] at homer
    exact homer ((OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, hz, by simp⟩)
  have hBA : B ⊆ A := Finset.image_subset_image (rowResidues_mono _ _ hKT)
  have hcard : 3 * A.card + B.card ≤ e + 2 := by
    have h := hrank _ hmiss
    rw [Fin.sum_univ_four] at h
    change A.card + A.card + A.card + B.card + 2 ≤ e + 4 at h
    omega
  have hnine (h : e = 9) : A.card ≤ 2 := by
    subst e
    have hab : (n : ZMod 9) ∉ A + A + A + B := by
      change (n : ZMod 9) ∉ 0 + A + A + A + B at homer
      simpa only [zero_add] using homer
    have hthree : (n : ZMod 9) ∉ A + A + A := by
      intro hh
      exact hab (Finset.mem_add.mpr ⟨n, hh, 0, hzB, by simp⟩)
    exact card_le_two_of_triple_omits_order9 A ((by decide : 3 ∣ 420).trans hclass) hthree
  have he' : (0 : ℝ) < e := by exact_mod_cast he₀
  have hsizeA : ((rowResidues F x T).card : ℝ) * e ≤ (A.card : ℝ) * x :=
    by exact_mod_cast hsize 0
  have hsizeB : ((rowResidues F x K).card : ℝ) * e ≤ (B.card : ℝ) * x :=
    by exact_mod_cast hsize 3
  by_cases hlarge : D ≤ e
  · right
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    have hde : (D : ℝ) ≤ e := by exact_mod_cast hlarge
    have hw : (3 * ((rowResidues F x T).card : ℝ) + (rowResidues F x K).card) * e ≤
        ((e : ℝ) + 2) * x := calc
      _ ≤ (3 * (A.card : ℝ) + B.card) * x := by linarith only [hsizeA, hsizeB]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
    calc
      _ ≤ ((e : ℝ) + 2) / e * x := by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ he').mpr hw
      _ = (1 + 2 / (e : ℝ)) * x := by rw [add_div, div_self he'.ne']
      _ ≤ _ := by
        have hdiv : (2 : ℝ) / e ≤ 2 / D := div_le_div_of_nonneg_left (by norm_num) hD' hde
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg x)
        linarith only [hdiv]
  · left
    have hscore := two_band_quarter_score hal har he₀ hnot (Finset.card_pos.mpr ⟨0, hzB⟩)
      (Finset.card_le_card hBA) hcard hnine
    have hAc : (A.card : ℝ) ≤ e := by
      exact_mod_cast (Finset.card_le_univ A).trans_eq (ZMod.card e)
    have hBc : (B.card : ℝ) ≤ e := by
      exact_mod_cast (Finset.card_le_univ B).trans_eq (ZMod.card e)
    have hBprefix : ∀ z : ℕ, 1 ≤ z → z ≤ K → z ∈ F → (z : ZMod e) ∈ B :=
      fun z _ hzK hzF => A16.mem_cast_prefix hex hzK hzF
    have hsum := Finset.sum_le_sum (s := B)
      (fun r _ => A16.labelCard_le_width (r := r) he₀ (hx ▸ hK))
    rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← A16.prefixCard_eq_sum_labels B hBprefix,
      ← hx] at hsum
    have hpSum : (semigroupPrefixCard F K : ℝ) * e ≤ (B.card : ℝ) * ((K : ℝ) - x + e) := calc
      _ ≤ (B.card : ℝ) * (((K : ℝ) - x) / e + 1) * e := mul_le_mul_of_nonneg_right hsum he'.le
      _ = _ := by field_simp
    have hn' : (0 : ℝ) ≤ n := by positivity
    have haη := mul_le_mul_of_nonneg_right hAc (mul_nonneg hη hn')
    have hbη := mul_le_mul_of_nonneg_right hBc (mul_nonneg hη hn')
    have htop := mul_le_mul_of_nonneg_left hxHi (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card)
    have hbottom := mul_le_mul_of_nonneg_left hWidth (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
    have hbound := mul_le_mul_of_nonneg_right ((div_le_iff₀ he').mp hscore) hn'
    have heD : (e : ℝ) ≤ D := by exact_mod_cast (le_of_not_ge hlarge)
    have herror := mul_le_mul_of_nonneg_right (hBc.trans heD) he'.le
    apply le_of_mul_le_mul_right _ he'
    nlinarith only [hpSum, hsizeA, htop, hbottom, haη, hbη, hbound, herror]

/-- The four-slot floor at equality. -/
theorem two_band_quarter_four {U : Ultrafilter ℕ} {F : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U F P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (F n))
    (hal : 3 / 28 ≤ a) (har : a ≤ 71 / 560) (hm : P anchor = benchmark) :
    (3 * benchmark - a) / 2 ≤ P (anchor - a) := by
  let x := fun n => leastPositive (F n)
  have ha : 0 < a := by linarith
  have hx := Row2.minimumPeriod hP (hclass.mono fun _ hn => hn.2) ha
  have hS₀ : 0 ≤ anchor := by norm_num [anchor]
  have hKlo : a < anchor - a := by norm_num [anchor]; linarith only [har]
  have hKt : anchor - a ≤ anchor := by linarith
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  let t : Fin 4 → ℝ := ![anchor, anchor, anchor, anchor - a]
  have ht (i : Fin 4) : 0 ≤ t i := by
    fin_cases i <;> first | exact hS₀ | exact ha.le.trans hKlo.le
  have htsum : ∑ i, t i ≤ 1 + a := by
    rw [Fin.sum_univ_four]
    change anchor + anchor + anchor + (anchor - a) ≤ 1 + a
    norm_num [anchor]
    linarith only [hal]
  obtain ⟨W, -, hW, hbud, hord, hrow⟩ := inwardTrim U F P x a (fun n => n) 1 4 t
    hP.toIsProfile hx hone (by linarith only [ha]) ht htsum
  let T := W 0
  let K := W 3
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 anchor) := hW 0
  have hK : Tendsto (fun n => (K n : ℝ) / n) U (𝓝 (anchor - a)) := hW 3
  have hZ : Tendsto (fun n => ((rowResidues (F n) (x n) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a anchor)) := hrow 0
  have hQ : Tendsto (fun n => ((rowResidues (F n) (x n) (K n)).card : ℝ) / n)
      U (𝓝 (P (anchor - a))) := by
    have hz : P (anchor - a - a) = 0 := profileZeroBelowScale U F P a hP.toIsProfile hP.scale _
      (by norm_num [anchor]; linarith only [hal])
    have hrow' : Tendsto (fun n => ((rowResidues (F n) (x n) (K n)).card : ℝ) / n)
        U (𝓝 (windowMass P a (anchor - a))) := hrow 3
    simpa only [windowMass, hz, sub_zero] using hrow'
  have hC := profileAlongCutoffs U F P hP.toIsProfile K _ hK
  have hmass : Tendsto (fun n => ((rowResidues (F n) (x n) (T n)).card : ℝ) / n +
      (semigroupPrefixCard (F n) (K n) : ℝ) / n) U (𝓝 (P anchor)) := by
    simpa only [windowMass, sub_add_cancel] using hZ.add hC
  let η : ℝ := 1 / 800000
  have hη : 0 < η := by dsimp [η]; linarith
  have htest : benchmark - 1 / 200000 + 2 * η < P anchor := by dsimp [η]; linarith
  have hxlim : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := hx.tendsto
  have hn : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hKwide := (hxlim.eventually_lt hK hKlo)
  have hWidth := (hK.sub hxlim).eventually
    (gt_mem_nhds (show anchor - a - a < anchor - 2 * a + η by linarith))
  have hxHi := hxlim.eventually (gt_mem_nhds (show a < a + η by linarith))
  have hlarge (D : ℕ) (hD : 0 < D) :
      3 * windowMass P a anchor + P (anchor - a) ≤ (1 + 2 / (D : ℝ)) * a := by
    have hDlim : Tendsto (fun n : ℕ => (D : ℝ) / n) U (𝓝 0) :=
      tendsto_div_of_abs_sub_le (K := D) hP.le_atTop (Eventually.of_forall fun _ => by simp)
    have hthin := (tendsto_const_nhds.add hDlim).eventually_lt hmass
      (show (benchmark - 1 / 200000 + 2 * η) + 0 < P anchor by rwa [add_zero])
    apply le_of_tendsto_of_tendsto ((hZ.const_mul 3).add hQ) (hxlim.const_mul _)
    filter_upwards [hn, hclass, hP.omits, hbud, hKwide, hWidth, hxHi, hthin] with
      n hnp hnclass hnom hnB hKx hWn hxn hlargeMass
    have hnr : (0 : ℝ) < n := by exact_mod_cast hnp
    have hKx' : x n ≤ K n := by exact_mod_cast ((div_lt_div_iff_of_pos_right hnr).mp hKx).le
    have hord' : K n ≤ T n := hord 3 0 hKt n
    have hWn' : (K n : ℝ) - x n ≤ (anchor - 2 * a + η) * n := by
      exact ((div_le_iff₀ hnr).mp (by simpa only [sub_div] using hWn.le))
    have hxn' : (x n : ℝ) ≤ (a + η) * n := (div_le_iff₀ hnr).mp hxn.le
    have hT₁ : W 1 n = T n := le_antisymm (hord 1 0 le_rfl n) (hord 0 1 le_rfl n)
    have hT₂ : W 2 n = T n := le_antisymm (hord 2 0 le_rfl n) (hord 0 2 le_rfl n)
    rw [Fin.sum_univ_four] at hnB
    change T n + W 1 n + W 2 n + K n + 1 ≤ n + x n at hnB
    rw [hT₁, hT₂] at hnB
    have hb : 3 * T n + K n + 1 ≤ n + x n := by omega
    rcases two_band_quarter_budget hal har hη.le hD hnom hnclass.1 rfl hnclass.2
        hKx' hord' hb hxn' hWn' with hcap | hbudget
    · change benchmark - 1 / 200000 + 2 * η + (D : ℝ) / n <
        ((rowResidues (F n) (x n) (T n)).card : ℝ) / n + (semigroupPrefixCard (F n) (K n) : ℝ) / n
        at hlargeMass
      rw [← add_div, ← mul_div_cancel_right₀ (benchmark - 1 / 200000 + 2 * η) hnr.ne', ← add_div] at hlargeMass
      exact (((div_lt_div_iff_of_pos_right hnr).mp hlargeMass).not_ge hcap).elim
    · simp only [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right hbudget hnr.le
  have hcap : 3 * windowMass P a anchor + P (anchor - a) ≤ a := by
    by_contra! hbad
    obtain ⟨D, hD⟩ := exists_nat_gt (2 * a / (3 * windowMass P a anchor + P (anchor - a) - a))
    have hden : 0 < 3 * windowMass P a anchor + P (anchor - a) - a := by linarith
    have hDpos : (0 : ℝ) < D := (div_pos (by linarith only [ha]) hden).trans hD
    have hDlt := (div_lt_iff₀ hden).mp hD
    have hprod := mul_le_mul_of_nonneg_right (hlarge D (by exact_mod_cast hDpos)) hDpos.le
    have hrhs : (1 + 2 / (D : ℝ)) * a * D = a * D + 2 * a := calc
      _ = (1 + 2 / (D : ℝ)) * D * a := by ring
      _ = _ := by rw [add_mul, one_mul, div_mul_cancel₀ _ hDpos.ne']; ring
    rw [hrhs] at hprod
    linarith only [hDlt, hprod]
  unfold windowMass at hcap
  linarith

end Erdos361.Reciprocal
