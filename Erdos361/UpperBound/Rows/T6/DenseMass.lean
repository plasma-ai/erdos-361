module

public import Erdos361.UpperBound.Rows.T6.DenseLabels
import Erdos361.UpperBound.Anchors.A16.Labels
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # First heights and masses in the normalized dense prefix -/

@[expose] public section

open Filter Topology

namespace Erdos361.T6

open Erdos361.Certificates.Dense (conductor)
open Shared

/-- The first members and normalized, residue-class-scaled masses of a dense prefix. -/
structure DenseMassData (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ)
    (a s : ℝ) (d u : ℕ) (E : Finset ℕ) where
  /-- Least positive member of each occupied nonzero label at a target. -/
  first : ℕ → ℕ → ℕ
  /-- First heights in the limit. -/
  height : ℕ → ℝ
  /-- Label masses in units of one residue class. -/
  mass : ℕ → ℝ
  /-- Each first member is eventually present and precedes every other member of its label. -/
  first_mem_min : ∀ r ∈ E, ∀ᶠ n : ℕ in U,
    first r n ∈ labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (r : ZMod d)) ∧
    ∀ x ∈ labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (r : ZMod d)), first r n ≤ x
  /-- The normalized first members converge. -/
  first_limit : ∀ r ∈ E, Tendsto (fun n => (first r n : ℝ) / n) U (𝓝 (height r))
  /-- The limiting first heights are within the counting interval. -/
  height_mem : ∀ r ∈ E, height r ∈ Set.Icc 0 s
  /-- The scaled label counts converge. -/
  mass_limit : ∀ r : ℕ, Tendsto
    (fun n : ℕ => (d : ℝ) *
      (labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (r : ZMod d))).card / n)
    U (𝓝 (mass r))
  /-- Every label mass is nonnegative. -/
  mass_nonneg : ∀ r, 0 ≤ mass r
  /-- All the mass lies in the normalized support together with zero. -/
  total : (d : ℝ) * P s = ∑ r ∈ insert 0 E, mass r
  /-- The zero class loses the interval below the least scale. -/
  zero_mass : mass 0 ≤ s - min a s
  /-- Packing above each first member bounds its label mass. -/
  packing : ∀ r ∈ E, mass r ≤ s - height r

private theorem normalized_eq_iff {d u : ℕ} (hu : IsUnit (u : ZMod d)) (x r : ZMod d) :
    (u : ZMod d) * x = r ↔ x = (u : ZMod d)⁻¹ * r := by
  constructor
  · intro hx
    rw [← hx, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  · intro hx
    rw [hx, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]

private theorem nonempty_of_mem_denseLabels {d u T r : ℕ} (hu : IsUnit (u : ZMod d))
    {S : AddSubmonoid ℕ} (hr : (r : ZMod d) ≠ 0) (h : (r : ZMod d) ∈ denseLabels S T d u) :
    (labelMembers S T d ((u : ZMod d)⁻¹ * (r : ZMod d))).Nonempty := by
  classical
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
  obtain ⟨hxT, hxS⟩ := Finset.mem_filter.mp hx
  have hx₀ : 1 ≤ x := by
    by_contra! h
    have : x = 0 := by omega
    subst x
    exact hr (by simpa using heq.symm)
  exact ⟨x, mem_labelMembers.mpr
    ⟨⟨hx₀, (Finset.mem_Icc.mp hxT).2⟩, hxS, (normalized_eq_iff hu _ _).mp heq⟩⟩

private theorem residue_mass_packing {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {d : ℕ} {r : ZMod d} {T f : ℕ → ℕ} {s c μ : ℝ} (hl : l ≤ atTop)
    (hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 s))
    (hf : Tendsto (fun n => (f n : ℝ) / n) l (𝓝 c))
    (hm : Tendsto (fun n : ℕ => (d : ℝ) * (labelMembers (S n) (T n) d r).card / n) l (𝓝 μ))
    (hpack : ∀ᶠ n in l, f n ≤ T n ∧ ∀ z ∈ labelMembers (S n) (T n) d r, f n ≤ z) :
    μ ≤ s - c := by
  have hdn : Tendsto (fun n : ℕ => (d : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)).mono_left hl
  have hlim := le_of_tendsto_of_tendsto hm ((hT.sub hf).add hdn) ?_
  swap
  · filter_upwards [hpack] with n hn
    have hi := mul_card_le_of_modEq (F := labelMembers (S n) (T n) d r) (A := f n) (B := T n)
      (fun z hz => ⟨by exact_mod_cast hn.2 z hz, by exact_mod_cast (mem_labelMembers.mp hz).1.2⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' d).mp
        ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm))
    rw [max_eq_right (by omega)] at hi
    have hr : (d : ℝ) * (labelMembers (S n) (T n) d r).card ≤ T n - (f n : ℝ) + d := by
      exact_mod_cast hi
    simpa [add_div, sub_div] using div_le_div_of_nonneg_right hr (Nat.cast_nonneg n)
  linarith

/-- The physical label realization gives limiting first heights and masses with exact
mass accounting, ordinary packing, and the least-scale loss from zero. -/
theorem denseMassData_of_labels {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d u : ℕ} {E : Finset ℕ} (hP : StandingProfile U S P a) (hs : 0 ≤ s)
    (hd : 0 < d) (hu : IsUnit (u : ZMod d)) (hE : E ⊆ Finset.Ioo 0 d)
    (hrealize : ∀ᶠ n : ℕ in U,
      denseLabels (S n) ⌊s * n⌋₊ d u = (insert 0 E).image (Nat.cast : ℕ → ZMod d)) :
    Nonempty (DenseMassData U S P a s d u E) := by
  classical
  let T (n : ℕ) := ⌊s * n⌋₊
  let L (r n : ℕ) := labelMembers (S n) (T n) d ((u : ZMod d)⁻¹ * (r : ZMod d))
  let f (r n : ℕ) := if h : (L r n).Nonempty then (L r n).min' h else 0
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs))
  have hfs (r n : ℕ) : f r n ≤ T n := by
    by_cases hn : (L r n).Nonempty
    · simp only [f, dite_eq_left hn]
      exact (mem_labelMembers.mp ((L r n).min'_mem hn)).1.2
    · simp [f, hn]
  have hfirst (r : ℕ) (hr : r ∈ E) :
      ∀ᶠ n in U, f r n ∈ L r n ∧ ∀ x ∈ L r n, f r n ≤ x := by
    have hrange := Finset.mem_Ioo.mp (hE hr)
    have hr₀ : (r : ZMod d) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hrange.2, ZMod.val_zero] at hv
      omega
    filter_upwards [hrealize] with n hn
    have hx : (r : ZMod d) ∈ denseLabels (S n) (T n) d u := by
      rw [show denseLabels (S n) (T n) d u = _ from hn]
      exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hr)
    have hne : (L r n).Nonempty := nonempty_of_mem_denseLabels hu hr₀ hx
    simp only [f, dite_eq_left hne]
    exact ⟨(L r n).min'_mem hne, fun x hx => (L r n).min'_le x hx⟩
  have hexHeight (r : ℕ) : ∃ c, 0 ≤ c ∧ c ≤ s ∧
      Tendsto (fun n => (f r n : ℝ) / n) U (𝓝 c) := by
    apply boundedTendsto U _ 0 s
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    exact (Nat.cast_le.mpr (hfs r n)).trans (Nat.floor_le (by positivity))
  choose height hheight₀ hheight₁ hheightLim using hexHeight
  have hexMass (r : ℕ) : ∃ μ, 0 ≤ μ ∧ μ ≤ (d : ℝ) * s ∧
      Tendsto (fun n : ℕ => (d : ℝ) * (L r n).card / n) U (𝓝 μ) := by
    apply boundedTendsto U _ 0 ((d : ℝ) * s)
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hC : (L r n).card ≤ T n := by
      have hC := Finset.card_le_card (show L r n ⊆ Finset.Icc 1 (T n) from
        fun z hz => Finset.mem_Icc.mpr (mem_labelMembers.mp hz).1)
      simpa [Nat.card_Icc] using hC
    have hCast : ((L r n).card : ℝ) ≤ s * n :=
      (Nat.cast_le.mpr hC).trans (Nat.floor_le (by positivity))
    refine ⟨by positivity, (div_le_iff₀ hn').mpr ?_⟩
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hCast (Nat.cast_nonneg d)
  choose mass hmass _ hmassLim using hexMass
  refine ⟨⟨f, height, mass, hfirst, fun r _ => hheightLim r, fun r _ => ⟨hheight₀ r, hheight₁ r⟩,
    hmassLim, hmass, ?_, ?_, ?_⟩⟩
  · have hfinite : (fun n => (d : ℝ) * prefixDensity (S n) n s) =ᶠ[U]
        (fun n => ∑ r ∈ insert 0 E, (d : ℝ) * (L r n).card / n) := by
      filter_upwards [hrealize] with n hn
      let A := (insert 0 E).image (fun r : ℕ => (u : ZMod d)⁻¹ * (r : ZMod d))
      have hcard := A16.prefixCard_eq_sum_labels (S := S n) (T := T n) A (by
        intro z hz₀ hzT hzS
        have hz : (u : ZMod d) * (z : ZMod d) ∈ denseLabels (S n) (T n) d u :=
          Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hzT⟩, hzS⟩, rfl⟩
        rw [show denseLabels (S n) (T n) d u = _ from hn] at hz
        obtain ⟨r, hr, hzr⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image.mpr ⟨r, hr, ((normalized_eq_iff hu _ _).mp hzr.symm).symm⟩)
      have hbound (r : ℕ) (hr : r ∈ insert 0 E) : r < d := by
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hd
        · exact (Finset.mem_Ioo.mp (hE hr)).2
      have hinj : Set.InjOn (fun r : ℕ => (u : ZMod d)⁻¹ * (r : ZMod d)) (↑(insert 0 E)) :=
        fun x hx y hy hxy => by
          apply (show (x : ZMod d) = (y : ZMod d) → x = y from fun h =>
            (ZMod.val_natCast_of_lt (hbound x hx)).symm.trans
              ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (hbound y hy))))
          have h := congrArg ((u : ZMod d) * ·) hxy
          simpa only [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul] using h
      dsimp [A] at hcard
      rw [Finset.sum_image hinj] at hcard
      change (d : ℝ) * ((semigroupPrefixCard (S n) (T n) : ℝ) / n) = _
      rw [hcard, Nat.cast_sum, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    have hlim := ((hP.tendsto s).const_mul (d : ℝ)).congr' hfinite
    exact tendsto_nhds_unique hlim (tendsto_finsetSum _ fun r _ => hmassLim r)
  · let z (n : ℕ) := min (leastPositive (S n)) (T n)
    have hz : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 (min a s)) := by
      refine (hP.scale.min hT).congr' (Eventually.of_forall fun n => ?_)
      dsimp [z]
      rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
    apply residue_mass_packing hP.le_atTop hT hz (hmassLim 0)
    exact Eventually.of_forall fun n => ⟨min_le_right _ _, fun x hx => by
      obtain ⟨⟨hx₀, -⟩, hxS, -⟩ := mem_labelMembers.mp hx
      exact (min_le_left _ _).trans (Nat.sInf_le ⟨hx₀, hxS⟩)⟩
  · intro r hr
    apply residue_mass_packing hP.le_atTop hT (hheightLim r) (hmassLim r)
    exact (hfirst r hr).mono fun n hn => ⟨hfs r n, hn.2⟩

private theorem conductor_nonneg {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) ≤ (conductor d : ℚ) := by
  rw [Rat.cast_nonneg]
  have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
  unfold conductor
  apply div_nonneg (by positivity)
  have hm := mul_nonneg (show (0 : ℚ) ≤ (30 / d : ℕ) by positivity) (show (0 : ℚ) ≤ d by positivity)
  nlinarith

/-- Each target word on the occupied labels pays the conductor height in first heights. -/
theorem DenseMassData.word_bound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d b u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hd : 2 ≤ d) (hu : IsUnit (u : ZMod d))
    (htail : DenseConductor U S d) (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (h : ℕ → ℕ) (hhit : (∑ r ∈ E, h r * r) % d = b) :
    ((1 - conductor d : ℚ) : ℝ) ≤ ∑ r ∈ E, (h r : ℝ) * D.height r := by
  by_contra! hsmall
  let H : ℝ := ∑ r ∈ E, (h r : ℝ) * D.height r
  let ε : ℝ := (1 - conductor d - H) / 2
  push_cast at hsmall
  have hε : 0 < ε := by dsimp [ε, H]; linarith
  have hεgap : H < 1 - conductor d - ε := by dsimp [ε, H]; linarith
  let M (n : ℕ) := ∑ r ∈ E, h r * D.first r n
  have hlim : Tendsto (fun n => (M n : ℝ) / n) U (𝓝 H) := by
    simp only [M, Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
    exact tendsto_finsetSum _ fun r hr => (D.first_limit r hr).const_mul (h r : ℝ)
  have hsmallM := hlim.eventually (gt_mem_nhds hεgap)
  have hfirst : ∀ᶠ n : ℕ in U, ∀ r ∈ E,
      D.first r n ∈ labelMembers (S n) ⌊s * n⌋₊ d ((u : ZMod d)⁻¹ * (r : ZMod d)) := by
    exact E.eventually_all.mpr fun r hr => (D.first_mem_min r hr).mono fun _ h => h.1
  have hfalse : ∀ᶠ n : ℕ in U, False := by
    filter_upwards [hsmallM, hfirst, hb, htail ε hε, hP.omits,
      hP.le_atTop (eventually_gt_atTop 0)] with n hMn hfn hbn htn hnS hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hMlt : (M n : ℝ) < (1 - conductor d - ε) * n := (div_lt_iff₀ hn').mp hMn
    have hMle : M n ≤ n := by
      have hcap : (1 : ℝ) - conductor d - ε ≤ 1 := by linarith [conductor_nonneg hd]
      have hMR : (M n : ℝ) ≤ n := hMlt.le.trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap hn'.le)
      exact_mod_cast hMR
    have hMS : M n ∈ S n := (S n).sum_mem fun r hr => by
      simpa [nsmul_eq_mul] using nsmul_mem (mem_labelMembers.mp (hfn r hr)).2.1 (h r)
    have hnorm : (u : ZMod d) * (M n : ZMod d) = ((∑ r ∈ E, h r * r : ℕ) : ZMod d) := by
      simp only [M, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      calc
        _ = (h r : ZMod d) * ((u : ZMod d) * (D.first r n : ZMod d)) := by ring
        _ = _ := by rw [(normalized_eq_iff hu _ _).mpr (mem_labelMembers.mp (hfn r hr)).2.2]
    have hmod : (M n : ZMod d) = n := by
      apply hu.mul_left_cancel
      rw [hnorm, hbn, ← ZMod.natCast_mod, hhit]
    have hdcomp : d ∣ n - M n := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hMle, hmod, sub_self]
    have hcomp : (conductor d + ε : ℝ) * n ≤ (n - M n : ℕ) := by
      rw [Nat.cast_sub hMle]
      linarith
    have hrest := htn (n - M n) (Nat.sub_le _ _) hdcomp hcomp
    exact hnS (by simpa [Nat.sub_add_cancel hMle] using (S n).add_mem hrest hMS)
  exact hfalse.exists.choose_spec

/-- The target-word bound can be restricted to any set of word labels in the support. -/
theorem DenseMassData.word_bound_on {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {d b u : ℕ} {E L : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hP : StandingProfile U S P a) (hd : 2 ≤ d) (hu : IsUnit (u : ZMod d))
    (htail : DenseConductor U S d) (hb : ∀ᶠ n : ℕ in U, (u : ZMod d) * (n : ZMod d) = b)
    (hLE : L ⊆ E) (h : ℕ → ℕ) (hhit : (∑ r ∈ L, h r * r) % d = b) :
    ((1 - conductor d : ℚ) : ℝ) ≤ ∑ r ∈ L, (h r : ℝ) * D.height r := by
  let g (r : ℕ) := if r ∈ L then h r else 0
  have hsum : ∑ r ∈ L, h r * r = ∑ r ∈ E, g r * r := calc
    _ = ∑ r ∈ L, g r * r := Finset.sum_congr rfl fun r hr => by simp [g, hr]
    _ = _ := Finset.sum_subset hLE fun r _ hr => by simp [g, hr]
  have hmass : ∑ r ∈ L, (h r : ℝ) * D.height r = ∑ r ∈ E, (g r : ℝ) * D.height r := calc
    _ = ∑ r ∈ L, (g r : ℝ) * D.height r := Finset.sum_congr rfl fun r hr => by simp [g, hr]
    _ = _ := Finset.sum_subset hLE fun r _ hr => by simp [g, hr]
  rw [hmass]
  exact D.word_bound hP hd hu htail hb g (hsum ▸ hhit)

/-- Upper bounds on each occupied label give the normalized physical mass objective. -/
theorem DenseMassData.mass_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s z : ℝ} {d u : ℕ} {E : Finset ℕ} (D : DenseMassData U S P a s d u E)
    (hd : 0 < d) (hE : 0 ∉ E) (hz : z ≤ min a s) {w : ℕ → ℝ}
    (hw : ∀ r ∈ E, D.mass r ≤ s - w r) :
    P s ≤ (((E.card : ℝ) + 1) * s - z - ∑ r ∈ E, w r) / d := by
  have H : (d : ℝ) * P s ≤ ((E.card : ℝ) + 1) * s - z - ∑ r ∈ E, w r := by
    rw [D.total, Finset.sum_insert hE]
    calc
      _ ≤ s - z + ∑ r ∈ E, (s - w r) :=
        add_le_add (D.zero_mass.trans (sub_le_sub_left hz s)) (Finset.sum_le_sum hw)
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const]; simp [nsmul_eq_mul]; ring
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact (le_div_iff₀ hd').mpr (by linarith)

end Erdos361.T6
