module

public import Erdos361.UpperBound.Outer.Bands.CoupledRows
public import Erdos361.UpperBound.Outer.Bands.Statement
import Erdos361.UpperBound.Outer.Bands.Compression
import Erdos361.UpperBound.Outer.Bands.Join
import Erdos361.UpperBound.Outer.Bands.OrderFiftyTwo
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.Bands.SelectiveHalf
import Erdos361.UpperBound.Outer.Bands.TopReservePhysical
import Erdos361.UpperBound.Outer.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The coupled reciprocal bands from 10 to 17

A coupled band holds once every top alternative has a passing branch up to a trim above the
compression threshold. The top projection of the original prefix either gives a direct
candidate bound or selects a listed top alternative with a physical source, and every anchor
height selects a listed anchor alternative. The half conditions come from sparsity, from the
low prime index `2k-1` on bands 10 and 12, and from the order-52 top on band 10.
-/

@[expose] public section

open Filter

namespace Erdos361

open OpenMathAgents (sumFinset)
open Certificates Certificates.BandsCoupled
open Certificates.BandsScalar (real le_real real_top)

/-- A budgeted pure word supplies a missing quotient index with its projected row rank, an
aperiodic projected sumset, and the target outside that sumset. -/
theorem exists_pureRowRank_aperiodic {S : AddSubmonoid ℕ} {n x Y h : ℕ} (hn : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hh : 0 < h) (hbudget : h * Y < n + x) :
    ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ 0 < d ∧ 1 ≤ (projectedBandRow S x Y d).card ∧
      h * ((projectedBandRow S x Y d).card - 1) + 2 ≤ d ∧
      Aperiodic (sumFinset (fun _ : Fin h => projectedBandRow S x Y d)) ∧
      (n : ZMod d) ∉ sumFinset (fun _ : Fin h => projectedBandRow S x Y d) := by
  let : NeZero x := ⟨hx.ne'⟩
  let A : Fin h → Finset (ZMod x) := fun _ => rowResidues S x Y
  have hmiss : (n : ZMod x) ∉ sumFinset A :=
    natCast_notMem_sumFinset_rowResidues hxS hn hbudget
  have hzero (i : Fin h) : (0 : ZMod x) ∈ A i := zero_mem_rowResidues S x Y
  obtain ⟨d, hdx, hd, hpre, hap, _, hrank, _⟩ :=
    Shared.kneserZModQuotient x h A hh fun i => ⟨0, hzero i⟩
  have hP : (fun i => (A i).image (ZMod.cast : ZMod x → ZMod d)) =
      fun _ : Fin h => projectedBandRow S x Y d := by
    funext i
    exact (projectedBandRow_eq_image S x Y d).symm
  rw [hP] at hpre hap
  have hnd : (n : ZMod d) ∉ sumFinset (fun _ : Fin h => projectedBandRow S x Y d) := by
    intro h'
    apply hmiss ((hpre _).mpr ?_)
    rw [ZMod.cast_natCast hdx]
    exact h'
  have hdn : ¬ d ∣ n := by
    intro hdn
    apply hnd
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdn]
    refine (OpenMathAgents.mem_sumFinset_iff _ _).mpr ⟨fun _ => 0, fun i => ?_, by simp⟩
    rw [projectedBandRow_eq_image]
    simpa using Finset.mem_image_of_mem ZMod.cast (hzero i)
  have hj : 1 ≤ (projectedBandRow S x Y d).card := by
    rw [projectedBandRow_eq_image]
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x Y)⟩
  have hsum := hrank _ hmiss
  simp only [A, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← projectedBandRow_eq_image] at hsum
  have hsub : h * ((projectedBandRow S x Y d).card - 1) + h =
      h * (projectedBandRow S x Y d).card := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  exact ⟨d, hdx, hdn, hd, hj, by omega, hap, hnd⟩

/-- A set whose fibers over `ZMod d` are at most half full has at most half the density of
its projection. -/
theorem two_mul_card_mul_le_of_fibers {x d : ℕ} (hd : 0 < d) (R : Finset (ZMod x))
    (hfib : ∀ b : ZMod d, 2 * d * (R.filter fun z => (ZMod.cast z : ZMod d) = b).card ≤ x) :
    2 * R.card * d ≤ (R.image (ZMod.cast : ZMod x → ZMod d)).card * x := by
  have hcount := Finset.card_le_mul_card_image (f := (ZMod.cast : ZMod x → ZMod d)) R
    (x / (2 * d)) (fun b _ => (Nat.le_div_iff_mul_le (by positivity)).2
      (by rw [Nat.mul_comm]; exact hfib b))
  calc 2 * R.card * d = R.card * (2 * d) := by ring
    _ ≤ x / (2 * d) * (R.image (ZMod.cast : ZMod x → ZMod d)).card * (2 * d) :=
        Nat.mul_le_mul_right _ hcount
    _ = (R.image (ZMod.cast : ZMod x → ZMod d)).card * (x / (2 * d) * (2 * d)) := by ring
    _ ≤ (R.image (ZMod.cast : ZMod x → ZMod d)).card * x :=
        Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

open Classical in
/-- A set at most half filling every coset of index `d` missing `n` has at most half the
density of its projection to `d`. -/
theorem two_mul_card_mul_le_of_cosets {n x d : ℕ} (hx : 0 < x) (hd : 0 < d) (hdx : d ∣ x)
    (hdn : ¬ d ∣ n) (R : Finset (ZMod x))
    (hcos : ∀ H : AddSubgroup (ZMod x), H.index = d → (n : ZMod x) ∉ H → ∀ g : ZMod x,
      2 * (R.filter fun u => u - g ∈ H).card ≤ Nat.card H) :
    2 * R.card * d ≤ (R.image (ZMod.cast : ZMod x → ZMod d)).card * x := by
  let : NeZero x := ⟨hx.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let ψ := (ZMod.castHom hdx (ZMod d)).toAddMonoidHom
  let H := ψ.ker
  have hsurj : Function.Surjective ψ := ZMod.castHom_surjective hdx
  have hindex : H.index = d := by
    change ψ.ker.index = d
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective ψ hsurj,
      AddSubgroup.card_top, Nat.card_zmod]
  have hmiss : (n : ZMod x) ∉ H := by
    rw [natCast_mem_iff_index_dvd, hindex]
    exact hdn
  have hH : Nat.card H * d = x := by rw [← hindex, AddSubgroup.card_mul_index, Nat.card_zmod]
  have hψ (z : ZMod x) : ψ z = ZMod.cast z := by simp [ψ, ZMod.castHom_apply]
  refine two_mul_card_mul_le_of_fibers hd R fun b => ?_
  obtain ⟨g, rfl⟩ := hsurj b
  have heq : (R.filter fun z => (ZMod.cast z : ZMod d) = ψ g) = R.filter fun u => u - g ∈ H := by
    ext u
    simp only [Finset.mem_filter, H, AddMonoidHom.mem_ker, map_sub, sub_eq_zero, ← hψ]
  rw [heq]
  have h : 2 * (R.filter fun u => u - g ∈ H).card ≤ Nat.card H := by
    convert hcos H hindex hmiss g
  calc 2 * d * (R.filter fun u => u - g ∈ H).card =
        d * (2 * (R.filter fun u => u - g ∈ H).card) := by ring
    _ ≤ d * Nat.card H := Nat.mul_le_mul_left _ h
    _ = x := by rw [Nat.mul_comm, hH]

/-- The predecessor of the ceiling of a literal at least two is positive and below it. -/
theorem beforeCeil_bounds {q : NQ} (hq : 2 ≤ real q) :
    1 ≤ BandsScalar.beforeCeil q ∧ (BandsScalar.beforeCeil q : ℝ) < real q := by
  have hden := NQ.den_pos q
  have hd : (0 : ℝ) < q.den := by exact_mod_cast hden
  have hq' : 2 * q.den ≤ q.num := by
    rw [real_eq, le_div_iff₀ hd] at hq
    exact_mod_cast hq
  change 1 ≤ (q.num - 1) / q.den ∧ (((q.num - 1) / q.den : ℕ) : ℝ) < real q
  refine ⟨(Nat.le_div_iff_mul_le hden).2 (by omega), ?_⟩
  rw [real_eq, lt_div_iff₀ hd]
  have h₁ : (q.num - 1) / q.den * q.den ≤ q.num - 1 := Nat.div_mul_le_self _ _
  have h₂ : (q.num - 1) / q.den * q.den < q.num := by omega
  exact_mod_cast h₂

/-- An anchor height in a band has a positive arity whose words fit the padding budget. -/
theorem anchorArity_bounds {k : ℕ} (hk : 2 ≤ k) {t₀ : NQ} (h₁ : 0 < t₀.num)
    (h₂ : t₀.le (BandsScalar.top k) = true) :
    0 < real t₀ ∧ 1 ≤ anchorArity t₀ ∧ (anchorArity t₀ : ℝ) * real t₀ < 1 := by
  have hpos : 0 < real t₀ := by
    rw [real_eq]
    have := NQ.den_pos t₀
    positivity
  have hle : real t₀ ≤ 1 / 2 := by
    have h := le_real h₂
    rw [real_top] at h
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact h.trans ((bandJoin_mem (by omega)).2.trans
      ((one_div_le_one_div_of_le (by norm_num) hk')))
  have hrec : real ((NQ.ofNat 1).div t₀) = 1 / real t₀ := by
    simp only [BandsScalar.real, NQ.val_div, NQ.val_ofNat, Rat.cast_div, Nat.cast_one,
      Rat.cast_one]
  have h2 : 2 ≤ real ((NQ.ofNat 1).div t₀) := by
    rw [hrec, le_div_iff₀ hpos]
    linarith
  obtain ⟨hh, hlt⟩ := beforeCeil_bounds h2
  refine ⟨hpos, hh, ?_⟩
  rw [hrec] at hlt
  have := mul_lt_mul_of_pos_right hlt hpos
  rwa [one_div_mul_cancel hpos.ne'] at this

/-- Every anchor height in a band has a listed anchor alternative with a physical source at
the height. -/
theorem exists_anchorSource {S : AddSubmonoid ℕ} {m k n x D : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hx : 0 < x) (hxS : x ∈ S) (hmiss : n ∉ S) (hmn : m ∣ n)
    (hD : 2 * anchorBound * ownBound ≤ D) {t₀ : NQ} (h₁ : 0 < t₀.num)
    (h₂ : t₀.le (BandsScalar.top k) = true) :
    ∃ sp, sp ∈ anchorSpecs m (anchorArity t₀) ∧ SpecSource S x ⌊real t₀ * n⌋₊ D sp := by
  obtain ⟨ht, hh, hlt⟩ := anchorArity_bounds hk h₁ h₂
  set h₀ := anchorArity t₀
  set Y₀ := ⌊real t₀ * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbudget : h₀ * Y₀ < n + x := by
    have hY : (Y₀ : ℝ) ≤ real t₀ * n := Nat.floor_le (by positivity)
    have h : (h₀ : ℝ) * Y₀ < n := by
      calc (h₀ : ℝ) * Y₀ ≤ h₀ * (real t₀ * n) := mul_le_mul_of_nonneg_left hY (by positivity)
        _ = (h₀ * real t₀) * n := by ring
        _ < 1 * n := mul_lt_mul_of_pos_right hlt hn'
        _ = n := one_mul _
    have h' : h₀ * Y₀ < n := by exact_mod_cast h
    omega
  obtain ⟨d, hdx, hdn, hd, hj, hr⟩ := exists_pureRowRank hmiss hxS hx hh hbudget
  set j := (projectedBandRow S x Y₀ d).card
  have hdm : ¬ d ∣ m := fun h' => hdn (h'.trans hmn)
  have hjd := projectedBandRow_card_le S x Y₀ hd
  have hd2 : 2 ≤ d := by omega
  have hcap : real (anchorCap h₀) = 1 / (h₀ : ℝ) + 1 / (anchorBound : ℝ) := by
    rw [anchorCap, real_add, real_reciprocal, real_ofFrac _ (by unfold anchorBound; norm_num),
      Nat.cast_one]
  rcases le_or_gt D d with hDd | hdD
  · refine ⟨.scalar (BandsScalar.reciprocal h₀) (NQ.ofNat 1), ?_, d, hdx, hd, hj,
      Or.inr ⟨hDd, h₀, hh, real_reciprocal h₀, by rw [real_ofNat, Nat.cast_one], hr⟩⟩
    simp [anchorSpecs]
  have hsmall : ((projectedBandRow S x Y₀ d).card : ℝ) / d ≤ real (anchorCap h₀) →
      ∃ sp, sp ∈ anchorSpecs m h₀ ∧ SpecSource S x Y₀ D sp := fun hc =>
    ⟨.scalar (anchorCap h₀) (anchorCap h₀), by simp [anchorSpecs], d, hdx, hd, hj,
      Or.inl ⟨hdD.le, hc, le_rfl⟩⟩
  have hjc := le_classBound hh hjd hr
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rcases lt_or_ge d anchorBound with hda | hda
  · cases hle : (NQ.ofFrac (classBound h₀ d) d).le (anchorCap h₀)
    · refine ⟨.fixed d (classBound h₀ d), ?_, hdx, hd, Nat.min_le_right _ _, ?_, hjc⟩
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨d, ?_, rfl⟩)
        have e₁ : Nat.blt 1 d = true := Nat.blt_eq.mpr (by omega)
        have e₂ : Nat.beq (Nat.mod m d) 0 = false := by
          cases h : Nat.beq (Nat.mod m d) 0
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)) hdm
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hda, ?_⟩
        simp only [e₁, e₂, hle, Bool.not_false, Bool.and_self]
      · calc 2 * d * ownBound ≤ 2 * anchorBound * ownBound :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hda.le)
          _ ≤ D := hD
    · apply hsmall
      have h := le_real hle
      rw [real_ofFrac _ hd] at h
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hjc) hdR.le).trans h
  · apply hsmall
    rw [hcap]
    have hrat := rankRatio_le_recip_add hh hd hj hr
    have hrec : (1 : ℝ) / d ≤ 1 / (anchorBound : ℝ) :=
      one_div_le_one_div_of_le (by unfold anchorBound; norm_num) (by exact_mod_cast hda)
    linarith

/-- The bounded scalar top cap is `1/k + 1/topProxy k`. -/
theorem real_topCap (k : ℕ) (hk : 0 < topProxy k) :
    real (topCap k) = 1 / (k : ℝ) + 1 / (topProxy k : ℝ) := by
  rw [topCap, real_add, real_reciprocal, real_ofFrac _ hk, Nat.cast_one]

/-- On the coupled bands the proxy is positive and at most the top bound, which is at
most 1000. -/
theorem topProxy_bounds {k : ℕ} (hk : 10 ≤ k) (hk' : k ≤ 17) :
    0 < topProxy k ∧ topProxy k ≤ topBound k ∧ topBound k ≤ 1000 := by
  interval_cases k <;> decide

/-- The top projection of a coupled band either contradicts an excess over the candidate or
selects a listed top alternative with a physical source and the half condition at its half
indices. -/
theorem coupled_top {S : AddSubmonoid ℕ} {m k n x D : ℕ} {s : ℝ} (hk : 10 ≤ k) (hk' : k ≤ 17)
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ)) (hn : 0 < n) (hmiss : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hmn : m ∣ n) (hD : 2 * 1000 * ownBound ≤ D)
    (hex : n * lowCutoffCandidate s n + 8 < (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ)) :
    ∃ tp ∈ topSpecs m k, SpecSource S x ⌊s * n⌋₊ D tp ∧
      ∀ d ∈ topHalf k tp, ∀ Y ≤ ⌊s * n⌋₊, d ∣ x →
        2 * (rowResidues S x Y).card * d ≤ (projectedBandRow S x Y d).card * x := by
  set E₀ := ⌊s * n⌋₊
  have hk0 : 0 < k := by omega
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨d, hdx, hdn, hd, hj, hr, hap, hnd⟩ :=
    exists_pureRowRank_aperiodic hmiss hxS hx hk0 (topWord_budget hk0 hn hx hs0.le hs')
  set j := (projectedBandRow S x E₀ d).card with hjdef
  have hdm : ¬ d ∣ m := fun h' => hdn (h'.trans hmn)
  have hjd := projectedBandRow_card_le S x E₀ hd
  have himage : ((rowResidues S x E₀).image (ZMod.cast : ZMod x → ZMod d)).card = j := by
    rw [hjdef, projectedBandRow_eq_image]
  obtain ⟨hP0, hPT, hT⟩ := topProxy_bounds hk hk'
  have hvacuous (tp : Spec) (h : topHalf k tp = []) :
      ∀ d ∈ topHalf k tp, ∀ Y ≤ E₀, d ∣ x →
        2 * (rowResidues S x Y).card * d ≤ (projectedBandRow S x Y d).card * x := by
    rw [h]
    intro _ h'
    simp at h'
  rcases lt_or_ge d (2 * k - 2) with hdJ | hdJ
  · have h := semigroupPrefixCard_le_of_smallTopRank hk hs hs' hmiss hxS hx hmin hdiv hd hdx hdn
      hdJ hr
    linarith
  rcases le_or_gt D d with hDd | hdD
  · refine ⟨.scalar (BandsScalar.reciprocal k) (NQ.ofNat 1), by simp [topSpecs],
      ⟨d, hdx, hd, hj, Or.inr ⟨hDd, k, hk0, real_reciprocal k, by rw [real_ofNat, Nat.cast_one],
        hr⟩⟩, hvacuous _ rfl⟩
  by_cases hj2 : j ≤ 2
  · have h := semigroupPrefixCard_le_of_twoProjectedClasses hk hs hs' hmiss hxS hx hmin hdx hd
      hdn hdiv (himage ▸ hj2)
    linarith
  by_cases hfew : j = 3 ∨ (j = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k)
  · have h := semigroupPrefixCard_le_of_smallTopReserve hk hs hs' hmiss hx hxS hmin hdx hdn hdiv
      (himage ▸ hr) (by simp only; exact hfew)
    linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hcap : (j : ℝ) / d ≤ real (topCap k)
  · exact ⟨.scalar (topCap k) (topCap k), by simp [topSpecs],
      ⟨d, hdx, hd, hj, Or.inl ⟨hdD.le, hcap, le_rfl⟩⟩, hvacuous _ rfl⟩
  have hdT : d < topBound k := by
    by_contra hdT
    push Not at hdT
    apply hcap
    rw [real_topCap k hP0]
    have hrat := rankRatio_le_recip_add hk0 hd hj hr
    have hrec : (1 : ℝ) / d ≤ 1 / (topProxy k : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hP0) (by exact_mod_cast hPT.trans hdT)
    linarith
  set J := Nat.succ (Nat.div (Nat.sub d 2) k) with hJdef
  have hJ : J = (d - 2) / k + 1 := rfl
  have hjJ : j ≤ J := by
    have : j - 1 ≤ (d - 2) / k := (Nat.le_div_iff_mul_le hk0).mpr (by rw [Nat.mul_comm]; omega)
    omega
  have hJd : J ≤ d := by
    have : (d - 2) / k ≤ d - 2 := Nat.div_le_self _ _
    omega
  have hret : retainedTop m k d = true := by
    have b₁ : Nat.ble (Nat.sub (Nat.mul 2 k) 2) d = true :=
      Nat.ble_eq.mpr (show 2 * k - 2 ≤ d by omega)
    have b₂ : Nat.beq (Nat.mod m d) 0 = false := by
      cases h : Nat.beq (Nat.mod m d) 0
      · rfl
      · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)) hdm
    have b₃ : Nat.ble 4 J = true := Nat.ble_eq.mpr (by omega)
    have b₄ : (Nat.beq J 4 && Nat.ble 11 k && Nat.ble (Nat.mul 3 d) (Nat.mul 10 k)) = false := by
      cases h : (Nat.beq J 4 && Nat.ble 11 k && Nat.ble (Nat.mul 3 d) (Nat.mul 10 k))
      · rfl
      · simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
        exact absurd (Or.inr ⟨by omega, h.1.2, h.2⟩) hfew
    have b₅ : (NQ.ofFrac J d).le (topCap k) = false := by
      cases h : (NQ.ofFrac J d).le (topCap k)
      · rfl
      · exfalso
        apply hcap
        have h' := le_real h
        rw [real_ofFrac _ hd] at h'
        exact (div_le_div_of_nonneg_right (by exact_mod_cast hjJ) hdR.le).trans h'
    show (Nat.ble (Nat.sub (Nat.mul 2 k) 2) d && !Nat.beq (Nat.mod m d) 0 && Nat.ble 4 J &&
      !(Nat.beq J 4 && Nat.ble 11 k && Nat.ble (Nat.mul 3 d) (Nat.mul 10 k)) &&
      !(NQ.ofFrac J d).le (topCap k)) = true
    rw [b₁, b₂, b₃, b₄, b₅]
    rfl
  refine ⟨.fixed d J, List.mem_append_right _ (List.mem_map.mpr
    ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hdT, hret⟩, rfl⟩),
    ⟨hdx, hd, hJd, ?_, hjJ⟩, ?_⟩
  · calc 2 * d * ownBound ≤ 2 * 1000 * ownBound :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ D := hD
  intro d' hd' Y hY h'x
  cases hb : (Nat.beq k 10 && Nat.beq d 52)
  · simp [topHalf, hb] at hd'
  simp only [topHalf, hb, Bool.cond_true, List.mem_singleton] at hd'
  simp only [Bool.and_eq_true, Nat.beq_eq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  subst hd'
  have h13 : ¬ 13 ∣ n := fun h13 => hdn (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
    (hdiv 4 (by norm_num) (by norm_num)) h13)
  have h6 : 6 ≤ j := by
    by_contra h6
    apply hcap
    rw [real_topCap 10 hP0, div_le_iff₀ hdR]
    have : (j : ℝ) ≤ 5 := by exact_mod_cast (show j ≤ 5 by omega)
    have e : topProxy 10 = 640 := rfl
    rw [e]
    push_cast
    linarith
  have hfib := order52_top_half26 (by convert hs using 2; norm_num) (by simpa using hs') hmiss
    hxS hx hmin
    hdiv hdx h13 hY (by linarith) h6 hap hnd
  rw [projectedBandRow_eq_image]
  exact two_mul_card_mul_le_of_fibers (by norm_num) _ fun b => by
    have := hfib b
    norm_num
    convert this using 2

/-- The half conditions of every layer of a coupled band: sparsity below `2k-2`, the top's
half indices, and the low prime index `2k-1` on the low rows of bands 10 and 12. -/
theorem coupled_half {S : AddSubmonoid ℕ} {k n x E E₀ : ℕ} {s : ℝ} {tp : Spec}
    (hk : 10 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ)) (hn : 0 < n)
    (hmiss : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hE : E ≤ ⌊bandJoin k * n⌋₊) (hE₀ : E ≤ E₀)
    (hsparse : SparsePhases S n x E₀ (2 * k - 2))
    (htop : ∀ d ∈ topHalf k tp, ∀ Y ≤ E₀, d ∣ x →
      2 * (rowResidues S x Y).card * d ≤ (projectedBandRow S x Y d).card * x)
    (hex : n * lowCutoffCandidate s n + 6 < (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ)) :
    ∀ i (low : Bool), i < ⌊bandJoin k / ((x : ℝ) / n)⌋₊ →
      (low = true → bandJoin k - i * ((x : ℝ) / n) ≤ real (lowHeight k)) →
      ∀ d, d ∣ x → ¬ d ∣ n → 0 < d → halfAt (halfBound k) (layerHalf k tp low) d = true →
        2 * (rowResidues S x (E - i * x)).card * d ≤
          (projectedBandRow S x (E - i * x) d).card * x := by
  intro i low hi hlow d hdx hdn hd hhalf
  have hY : E - i * x ≤ E₀ := (Nat.sub_le _ _).trans hE₀
  simp only [halfAt, Bool.or_eq_true, Nat.blt_eq, List.any_eq_true, Nat.beq_eq] at hhalf
  rcases hhalf with hdJ | ⟨e, he, rfl⟩
  · exact two_mul_row_card_mul_le_projectedBandRow hx hd hdx hdn hdJ hsparse hY
  cases low with
  | false => exact htop d he _ hY hdx
  | true =>
    simp only [layerHalf, Bool.cond_true, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact htop d he _ hY hdx
    have ht := hlow rfl
    have hpos := rowHeight_pos (k := k) (by positivity : (0 : ℝ) < (x : ℝ) / n) hi
    cases hb : (Nat.beq k 10 || Nat.beq k 12)
    · rw [real_lowHeight_of_false hb] at ht
      linarith
    have hk' : k = 10 ∨ k = 12 := by
      simp only [Bool.or_eq_true, Nat.beq_eq] at hb
      exact hb
    have hlowR : real (lowHeight k) = 1 / (2 * (k : ℝ)) := by
      have e : lowHeight k = NQ.ofFrac 1 (2 * k) := by
        unfold lowHeight
        rw [hb]
        rfl
      rw [e, real_ofFrac _ (by omega)]
      push_cast
      ring
    rw [hlowR] at ht
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hrow := rowTop_le hn hx hE hi
    have h2k : 2 * k * (E - i * x) ≤ n := by
      have hkR : (0 : ℝ) < 2 * k := by positivity
      have h₁ := mul_le_mul_of_nonneg_left ht hn'.le
      have h₂ : (n : ℝ) * (1 / (2 * (k : ℝ))) * (2 * k) = n := by field_simp
      have h₃ : ((2 * k * (E - i * x) : ℕ) : ℝ) ≤ n := by
        push_cast
        nlinarith
      exact_mod_cast h₃
    rw [projectedBandRow_eq_image]
    exact two_mul_card_mul_le_of_cosets hx hd hdx hdn _ fun H hH hnH g =>
      lowPrimeBand_half hk' hs hs' hmiss hxS hx hmin hdiv h2k hH hnH hex g

/-- On a coupled band the trim quadratic is largest at the join. -/
theorem bandTrimQuadratic_le_join {k : ℕ} (hk : 10 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ)) :
    (s + bandBase k s) ^ 2 - bandBase k s ≤
      (bandJoin k + bandBaseline k) ^ 2 - bandBaseline k := by
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hJ : bandJoin k = 1 / ((k : ℝ) + 1) + bandBaseline k := by
    unfold bandJoin bandBaseline
    field_simp
    ring
  have hB0 : 0 < bandBaseline k := by unfold bandBaseline; positivity
  have hsk : s ≤ 1 / 10 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have hBs : bandBaseline k ≤ 1 / 10 := by
    unfold bandBaseline
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hbase : bandBase k s = max (bandBaseline k) (s - 1 / ((k : ℝ) + 1)) := rfl
  rw [hbase, hJ]
  rcases le_total (s - 1 / ((k : ℝ) + 1)) (bandBaseline k) with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h]
    have h₁ : 0 ≤ s - (1 / ((k : ℝ) + 1) + bandBaseline k) := by linarith
    have h₂ : 0 ≤ 1 - 4 * (s + bandBaseline k) := by linarith
    nlinarith [mul_nonneg h₁ h₂]

/-- Above a trim whose square exceeds the join quadratic by `(k+3)/n`, the compression bound
contradicts an excess over the candidate. -/
theorem coupled_trim {S : AddSubmonoid ℕ} {n x k : ℕ} {s A : ℝ} (hk : 10 ≤ k)
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ)) (hmiss : n ∉ S) (hxS : x ∈ S)
    (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hA0 : 0 ≤ A)
    (hgap : ((k : ℝ) + 3) ≤ n * (A ^ 2 - ((bandJoin k + bandBaseline k) ^ 2 - bandBaseline k)))
    (hex : n * lowCutoffCandidate s n + 2 < (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ)) :
    (x : ℝ) / n ≤ A := by
  by_contra h
  push Not at h
  have hn0 : (0 : ℝ) < n := by
    rcases (Nat.cast_nonneg (α := ℝ) n).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hgap
      simp at hgap
      linarith
  have hxA : A * n < x := by rwa [lt_div_iff₀ hn0] at h
  have hq := bandTrimQuadratic_le_join hk hs hs'
  set F := (bandJoin k + bandBaseline k) ^ 2 - bandBaseline k
  set B := bandBase k s
  have hmargin : (s * n + n * B) ^ 2 - n * (n * B) + n * ((k : ℝ) + 3) ≤ (x : ℝ) ^ 2 := by
    have e : (s * n + n * B) ^ 2 - n * (n * B) = (n : ℝ) ^ 2 * ((s + B) ^ 2 - B) := by ring
    rw [e]
    have h₁ := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ))
    have h₂ := mul_le_mul_of_nonneg_left hgap hn0.le
    have h₃ : (A * n) ^ 2 < (x : ℝ) ^ 2 := by
      have := mul_nonneg hA0 hn0.le
      nlinarith
    nlinarith
  have := semigroupPrefixCard_le_of_compression hk hs hs' hmiss hxS hx hmin hmargin
  linarith

/-- A corrected sum below the baseline at the join bounds the original prefix. -/
theorem semigroupPrefixCard_le_of_correctedSum {S : AddSubmonoid ℕ} {k n x D : ℕ} {s : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hB : ∑ i ∈ Finset.range ⌊bandJoin k / ((x : ℝ) / n)⌋₊,
      correctedBandRowMass S k n x ⌊min s (bandJoin k) * n⌋₊ D i ≤ bandBaseline k) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * bandBase k s + n * (bandJoin k / D) + D + 1 := by
  let E := ⌊min s (bandJoin k) * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE : E ≤ ⌊bandJoin k * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hsum := sum_bandRowMass_le_corrected (S := S) (k := k) (E := E) (D := D) hn hx
  dsimp only at hsum
  rw [sum_bandRowMass_eq hn hx hxS hmin hE] at hsum
  have hcount : (semigroupPrefixCard S E : ℝ) / n ≤ bandBaseline k + bandJoin k / D + (D : ℝ) / n :=
    hsum.trans (by linarith)
  rw [div_le_iff₀ hn', add_mul, add_mul, div_mul_cancel₀ _ hn'.ne'] at hcount
  have hclip : (semigroupPrefixCard S ⌊min s (bandJoin k) * n⌋₊ : ℝ) ≤
      n * bandBaseline k + (n * (bandJoin k / D) + D) := by
    change (semigroupPrefixCard S E : ℝ) ≤ _
    linarith
  linarith [semigroupPrefixCard_le_of_join_clip S hclip]

/-- A coupled band holds when every top alternative has a branch passing up to a trim above
the compression threshold at the join. -/
theorem semigroupUpperOnBand_of_coupled {m k : ℕ} {A : NQ} (hk : 10 ≤ k) (hk' : k ≤ 17)
    (hm : 0 < m) (hmdiv : ∀ n, (∀ i, 0 < i → i ≤ k + 1 → i ∣ n) → m ∣ n)
    (hA : (bandJoin k + bandBaseline k) ^ 2 - bandBaseline k < real A ^ 2)
    (hbr : ∀ tp ∈ topSpecs m k, ∃ b, branchOK m k A tp b = true) :
    SemigroupUpperOnBand k := by
  classical
  intro s hs hs' ε hε
  have hk0 : 0 < k := by omega
  have hkR : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hjoin : 0 < bandJoin k := by unfold bandJoin bandBaseline; positivity
  set gap := real A ^ 2 - ((bandJoin k + bandBaseline k) ^ 2 - bandBaseline k)
  have hgap : 0 < gap := by simp only [gap]; linarith
  obtain ⟨D, hD⟩ := exists_nat_gt (max 1600000 (3 * bandJoin k / ε))
  have hD₁ : (1600000 : ℝ) < D := (le_max_left _ _).trans_lt hD
  have hD₂ : 3 * bandJoin k / ε < D := (le_max_right _ _).trans_lt hD
  have hDN : 2 * 1000 * ownBound ≤ D := by
    have : (1600000 : ℕ) < D := by exact_mod_cast hD₁
    unfold ownBound
    omega
  have hD' : (0 : ℝ) < D := by linarith
  have hsmallError : bandJoin k / D ≤ ε / 3 := by
    rw [div_le_iff₀ hD']
    have h := (div_lt_iff₀ hε).mp hD₂
    linarith
  have hbigN : ∀ᶠ n : ℕ in atTop,
      max (max (8 / ε) (3 * ((D : ℝ) + 1) / ε)) (((k : ℝ) + 3) / gap) ≤ (n : ℝ) :=
    (eventually_ge_atTop ⌈max (max (8 / ε) (3 * ((D : ℝ) + 1) / ε)) (((k : ℝ) + 3) / gap)⌉₊).mono
      fun _ hn => (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [← eventually_atTop]
  filter_upwards [hbigN, eventually_gt_atTop 0] with n hn hn0
  intro S hmiss
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hexc : 8 ≤ (n : ℝ) * ε := by
    have h := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    rwa [div_le_iff₀ hε] at h
  have herr : (n : ℝ) * (bandJoin k / D) + D + 1 ≤ n * ε := by
    have h := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    rw [div_le_iff₀ hε] at h
    linarith [mul_le_mul_of_nonneg_left hsmallError hnR.le]
  have hgapN : ((k : ℝ) + 3) ≤ n * gap := by
    have h := (le_max_right _ _).trans hn
    rw [div_le_iff₀ hgap] at h
    linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs2 : s ≤ 1 / 2 :=
    hs'.trans ((one_div_le_one_div_of_le (by norm_num) hkR).trans (by norm_num))
  by_contra! hbad
  have hex : n * lowCutoffCandidate s n + 8 < (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) := by
    nlinarith
  by_cases hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n
  swap
  · push Not at hdiv
    obtain ⟨q, hq, hqk, hqd⟩ := hdiv
    have hqs : ((q : ℝ) - 1) * s ≤ 1 := by
      have hqR : (q : ℝ) ≤ k + 1 := by exact_mod_cast hqk
      have h := mul_le_mul_of_nonneg_right (show (q : ℝ) - 1 ≤ k by linarith) hs0.le
      have h₁ := (le_div_iff₀ (show 0 < (k : ℝ) by positivity)).mp hs'
      nlinarith
    have h := semigroupPrefixCard_le_of_not_dvd hs0 hs2 hq hqd hqs hmiss
    linarith
  have hmn := hmdiv n hdiv
  have hpos : 0 < semigroupPrefixCard S ⌊s * n⌋₊ := by
    have h := bandBase_le_lowCutoffCandidate (by omega : 1 ≤ k) hs hs' hs2 n
    have hB₀ : 0 < bandBaseline k := by unfold bandBaseline; positivity
    have hbase : 0 < bandBase k s := hB₀.trans_le (le_max_left _ _)
    have hc := (mul_pos hnR (show 0 < lowCutoffCandidate s n + ε by linarith)).trans hbad
    exact_mod_cast hc
  let T := (Finset.Icc 1 ⌊s * n⌋₊).filter (· ∈ S)
  have hT : T.Nonempty := Finset.card_pos.mp hpos
  let x := T.min' hT
  obtain ⟨hxI, hxS⟩ := Finset.mem_filter.mp (T.min'_mem hT)
  obtain ⟨hx, hxE⟩ := Finset.mem_Icc.mp hxI
  have hmin (y : ℕ) (hyS : y ∈ S) (hy : 0 < y) : x ≤ y := by
    by_cases h : y ≤ ⌊s * n⌋₊
    · exact T.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy, h⟩, hyS⟩)
    · omega
  by_cases hsparse : SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)
  swap
  · have h := semigroupPrefixCard_le_of_not_sparsePhases (by omega : 5 ≤ k) hs hs' hmiss hxS hx
      hxE hdiv hsparse
    linarith
  have hA0 : 0 ≤ real A := real_nonneg A
  have hAx : (x : ℝ) / n ≤ real A :=
    coupled_trim hk hs hs' hmiss hxS hx hmin hA0 hgapN (by linarith)
  obtain ⟨tp, htp, hsrc, hth⟩ :=
    coupled_top hk hk' hs hs' hn0 hmiss hxS hx hmin hdiv hmn hDN hex
  obtain ⟨b, hb⟩ := hbr tp htp
  have hanchor (t₀ : NQ) : ∃ sp : Spec, 0 < t₀.num → t₀.le (BandsScalar.top k) = true →
      sp ∈ anchorSpecs m (anchorArity t₀) ∧ SpecSource S x ⌊real t₀ * n⌋₊ D sp := by
    by_cases h : 0 < t₀.num ∧ t₀.le (BandsScalar.top k) = true
    · obtain ⟨sp, h₁, h₂⟩ := exists_anchorSource (by omega) hn0 hx hxS hmiss hmn
        (le_trans (by unfold anchorBound ownBound; norm_num) hDN) h.1 h.2
      exact ⟨sp, fun _ _ => ⟨h₁, h₂⟩⟩
    · exact ⟨tp, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose alt halt using hanchor
  have hE : ⌊min s (bandJoin k) * n⌋₊ ≤ ⌊bandJoin k * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hE₀ : ⌊min s (bandJoin k) * n⌋₊ ≤ ⌊s * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  have hmodel := coupledModel_of_physical (alt := alt) hk0 hn0 hx hxS hmin hmiss hm hmn
    (le_trans (by unfold ownBound; norm_num) hDN) hE hE₀ hsrc halt
    (coupled_half hk hs hs' hn0 hmiss hxS hx hmin hdiv hE hE₀ hsparse hth (by linarith))
  have hsum := sum_le_of_branchOK (by omega) hb hmodel (by positivity) hAx
  have h := semigroupPrefixCard_le_of_correctedSum hn0 hx hxS hmin hsum
  have hBL := bandBase_le_lowCutoffCandidate (by omega : 1 ≤ k) hs hs' hs2 n
  have hBLE := mul_le_mul_of_nonneg_left hBL hnR.le
  linarith

end Erdos361
