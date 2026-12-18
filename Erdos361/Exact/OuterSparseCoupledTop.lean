module

public import Erdos361.Exact.OuterSparseData
public import Erdos361.UpperBound.Outer.Bands.CoupledComplete
import all Erdos361.UpperBound.Outer.Bands.OrderFiftyTwo
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Erdos361.UpperBound.Outer.Bands.SelectiveHalf
import Erdos361.UpperBound.Outer.LowBands.Quotient
import Erdos361.UpperBound.Outer.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Physical rows of the coupled outer bands at equality

Outside the exceptional quotients each missing index has at least
three top labels. This supplies both half conditions without a
strict excess in the prefix count.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open OpenMathAgents (sumFinset)
open scoped Pointwise
open Certificates Certificates.BandsCoupled
open Certificates.BandsScalar (real le_real real_top)

private theorem outer_top_labels {S : AddSubmonoid ℕ} {n x k d : ℕ} {s : ℝ}
    (hno : ¬ OuterExceptional S n s k) (hx : x = leastPositive S)
    (hd : 0 < d) (hdx : d ∣ x) (hdn : ¬ d ∣ n) :
    3 ≤ ((rowResidues S x ⌊s * n⌋₊).image (ZMod.cast : ZMod x → ZMod d)).card := by
  rw [image_cast_rowResidues hdx]
  by_contra! hsmall
  exact hno ⟨d, hd, hx ▸ hdx, hdn, Or.inl (by omega)⟩

/-- At order 52 the reduction modulo 13 has at least three labels,
which forces the half condition on every fiber modulo 26. -/
private theorem outer_order52_half {S : AddSubmonoid ℕ} {n x Y : ℕ} {s : ℝ}
    (hx : 0 < x) (hx' : x = leastPositive S) (hno : ¬ OuterExceptional S n s 10)
    (h₅₂ : 52 ∣ x) (h₁₃ : ¬ 13 ∣ n) (hY : Y ≤ ⌊s * n⌋₊) :
    let P := projectedBandRow S x ⌊s*n⌋₊ 52
    6 ≤ P.card → Aperiodic (sumFinset (fun _ : Fin 10 => P)) →
      (n : ZMod 52) ∉ sumFinset (fun _ : Fin 10 => P) →
      ∀ b : ZMod 26, 52 * ((rowResidues S x Y).filter
        (fun z => (ZMod.cast z : ZMod 26) = b)).card ≤ x := by
  intro P hP hap homit b
  let : NeZero x := ⟨hx.ne'⟩
  have hp : Aperiodic P := Shared.Aperiodic.of_add (Y := sumFinset (fun _ : Fin 9 => P)) (by
    rw [add_comm]
    exact hap)
  have hQ : 3 ≤ (P.image (ZMod.cast : ZMod 52 → ZMod 13)).card := by
    change 3 ≤ (((rowResidues S x ⌊s*n⌋₊).image (ZMod.cast : ZMod x → ZMod 52)).image
      (ZMod.cast : ZMod 52 → ZMod 13)).card
    rw [nested_cast_image (by decide : 13 ∣ 52) h₅₂]
    exact outer_top_labels hno hx' (by decide) ((by decide : 13 ∣ 52).trans h₅₂) h₁₃
  obtain ⟨z, hzb, hz⟩ := exists_missing_lift_mod52 P hP hp homit (by
    rw [nested_cast_image (by decide : 2 ∣ 26) (by decide : 26 ∣ 52)]
    exact two_parities_of_aperiodic_ten P hP hap) (by
    rw [nested_cast_image (by decide : 13 ∣ 26) (by decide : 26 ∣ 52)]
    exact hQ) b
  let F := (rowResidues S x Y).filter fun u => (ZMod.cast u : ZMod 26) = b
  let C := F.image (ZMod.cast : ZMod x → ZMod 52)
  let T := Finset.univ.filter fun v : ZMod 52 => reduce52 v = b
  have hsub : C ⊆ T := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (DFunLike.congr_fun (ZMod.castHom_comp (by decide : 26 ∣ 52) h₅₂) u).trans
        (Finset.mem_filter.mp hu).2⟩
  have hzC : z ∉ C := by
    intro hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    exact hz (Finset.mem_image_of_mem _ (rowResidues_mono S x hY (Finset.mem_filter.mp hu).1))
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr
    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzb⟩, hzC⟩)
  have hsize := fiber52_le_two b
  change T.card ≤ 2 at hsize
  have hf := Shared.card_mul_card_le_card_image_mul
    (ZMod.castHom h₅₂ (ZMod 52)).toAddMonoidHom (ZMod.castHom_surjective h₅₂) F
  simp only [ZMod.card] at hf
  change F.card * 52 ≤ C.card * x at hf
  change 52 * F.card ≤ x
  rw [Nat.mul_comm]
  exact hf.trans ((Nat.mul_le_mul_right x (show C.card ≤ 1 by omega)).trans_eq (Nat.one_mul _))

open Classical in
/-- A low-row majority at the prime index would leave at most two
labels at the top. -/
private theorem outer_low_half {S : AddSubmonoid ℕ} {n x Y k : ℕ} {s : ℝ}
    (hk : k = 10 ∨ k = 12) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k)
    (hn : n ∉ S) (hxS : x ∈ S) (hx : 0 < x) (hx' : x = leastPositive S)
    (hY : 2 * k * Y ≤ n)
    {H : AddSubgroup (ZMod x)} (hH : H.index = 2 * k - 1) (hnH : (n : ZMod x) ∉ H)
    (hno : ¬ OuterExceptional S n s k)
    (g : ZMod x) : 2 * ((rowResidues S x Y).filter fun u => u - g ∈ H).card ≤ Nat.card H := by
  let : NeZero x := ⟨hx.ne'⟩
  have hp : (2 * k - 1).Prime := by rcases hk with rfl | rfl <;> decide
  have hdx : H.index ∣ x := by simpa [Nat.card_zmod] using H.index_dvd_card
  have hd0 : 0 < H.index := hH.symm ▸ hp.pos
  let E := ⌊s * n⌋₊
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hks : (k : ℝ) * s ≤ 1 := by
    rwa [mul_comm, ← le_div_iff₀ hkR]
  have hkE : k * E ≤ n := by
    have hER : (E : ℝ) ≤ s * n := Nat.floor_le (by positivity)
    exact_mod_cast (show (k : ℝ) * E ≤ n by nlinarith)
  have hY' : k * (2 * Y) ≤ n := by simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hY
  have hE' : k * ((k - 1) * E) ≤ (k - 1) * n := by
    simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left (k - 1) hkE
  have hadd : (k - 1) * n + n = k * n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hbudget : (k - 1) * E + 2 * Y < n + x := by
    have h := Nat.add_le_add hE' hY'
    rw [← Nat.mul_add, hadd] at h
    exact lt_of_le_of_lt (Nat.le_of_mul_le_mul_left h (by omega)) (by omega)
  by_contra hmaj
  have hcard := card_topRows_le_two_of_primeMajority (by omega) hn hxS hx hbudget hp hH
    (not_le.mp hmaj)
  have hmany := outer_top_labels hno hx' hd0 hdx (not_index_dvd_of_natCast_notMem hnH)
  unfold E at hcard
  omega

/-- Select a physical top source. The remaining small ranks would
supply one of the exceptional quotients. -/
theorem outer_coupled_top {S : AddSubmonoid ℕ} {m k n x D : ℕ} {s : ℝ} (hk : 10 ≤ k) (hk' : k ≤ 17)
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ)) (hn : 0 < n) (hmiss : n ∉ S)
    (hxS : x ∈ S) (hx : 0 < x)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hmn : m ∣ n) (hD : 2 * 1000 * ownBound ≤ D)
    (hx' : x = leastPositive S) (hno : ¬ OuterExceptional S n s k) :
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
  have himage : ((rowResidues S x E₀).image (ZMod.cast : ZMod x → ZMod d)).card = j := by
    rw [hjdef, projectedBandRow_eq_image]
  obtain ⟨hP0, hPT, hT⟩ := topProxy_bounds hk hk'
  have hvacuous (tp : Spec) (h : topHalf k tp = []) :
      ∀ d ∈ topHalf k tp, ∀ Y ≤ E₀, d ∣ x →
        2 * (rowResidues S x Y).card * d ≤ (projectedBandRow S x Y d).card * x := by
    rw [h]
    intro _ h'
    simp at h'
  have hj3 : 3 ≤ j := (outer_top_labels hno hx' hd hdx hdn).trans_eq himage
  have hdJ : 2 * k - 2 ≤ d := by
    have : 2 * k ≤ k * (j - 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  rcases le_or_gt D d with hDd | hdD
  · refine ⟨.scalar (BandsScalar.reciprocal k) (NQ.ofNat 1), by simp [topSpecs],
      ⟨d, hdx, hd, hj, Or.inr ⟨hDd, k, hk0, real_reciprocal k, by rw [real_ofNat, Nat.cast_one],
        hr⟩⟩, hvacuous _ rfl⟩
  have hfew : ¬ (j = 3 ∨ (j = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k)) := by
    intro h
    apply hno
    refine ⟨d, hd, hx' ▸ hdx, hdn, Or.inr ?_⟩
    have hproj : (rowResidues S d E₀).card = j := by
      rw [← image_cast_rowResidues hdx]
      exact himage
    change k * ((rowResidues S d E₀).card - 1) + 2 ≤ d ∧ _
    rw [hproj]
    exact ⟨hr, h.imp_right fun h => ⟨h.1, h.2.2⟩⟩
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
  set J := Nat.succ (Nat.div (Nat.sub d 2) k)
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
  have hfib := outer_order52_half hx hx' hno hdx h13 hY h6 hap hnd
  rw [projectedBandRow_eq_image]
  exact two_mul_card_mul_le_of_fibers (by norm_num) _ fun b => by
    have := hfib b
    norm_num
    convert this using 2

/-- The half conditions of every layer of a coupled band: sparsity below `2k-2`, the top's
half indices, and the low prime index `2k-1` on the low rows of bands 10 and 12. -/
theorem outer_coupled_half {S : AddSubmonoid ℕ} {k n x E E₀ : ℕ} {s : ℝ} {tp : Spec}
    (hk : 10 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ)) (hn : 0 < n)
    (hmiss : n ∉ S) (hxS : x ∈ S) (hx : 0 < x)
    (hE : E ≤ ⌊bandJoin k * n⌋₊) (hE₀ : E ≤ E₀)
    (hsparse : SparsePhases S n x E₀ (2 * k - 2))
    (htop : ∀ d ∈ topHalf k tp, ∀ Y ≤ E₀, d ∣ x →
      2 * (rowResidues S x Y).card * d ≤ (projectedBandRow S x Y d).card * x)
    (hx' : x = leastPositive S) (hno : ¬ OuterExceptional S n s k) :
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
      outer_low_half hk' hs hs' hmiss hxS hx hx' h2k hH hnH hno g

/-- The corrected row masses satisfy a coupled model for one of
the listed top alternatives, with a physical choice at each anchor. -/
theorem outer_coupled_model {S : AddSubmonoid ℕ} {m k n D : ℕ} {s : ℝ}
    (hk : 10 ≤ k) (hk' : k ≤ 17) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / (k : ℝ))
    (hn : 0 < n) (hmiss : n ∉ S) (hxS : leastPositive S ∈ S) (hx : 0 < leastPositive S)
    (hmin : ∀ y ∈ S, 0 < y → leastPositive S ≤ y)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hm : 0 < m) (hmn : m ∣ n)
    (hD : 2 * 1000 * ownBound ≤ D)
    (hsparse : SparsePhases S n (leastPositive S) ⌊s * n⌋₊ (2 * k - 2))
    (hno : ¬ OuterExceptional S n s k) :
    ∃ tp ∈ topSpecs m k, ∃ alt : NQ → Spec,
      CoupledModel m k tp alt ((leastPositive S : ℝ) / n)
        (correctedBandRowMass S k n (leastPositive S) ⌊min s (bandJoin k) * n⌋₊ D) := by
  let x := leastPositive S
  obtain ⟨tp, htp, hsrc, hth⟩ :=
    outer_coupled_top hk hk' hs hs' hn hmiss hxS hx hdiv hmn hD rfl hno
  have hanchor (t₀ : NQ) : ∃ sp : Spec, 0 < t₀.num → t₀.le (BandsScalar.top k) = true →
      sp ∈ anchorSpecs m (anchorArity t₀) ∧ SpecSource S x ⌊real t₀ * n⌋₊ D sp := by
    by_cases h : 0 < t₀.num ∧ t₀.le (BandsScalar.top k) = true
    · obtain ⟨sp, h₁, h₂⟩ := exists_anchorSource (by omega) hn hx hxS hmiss hmn
        (le_trans (by unfold anchorBound ownBound; norm_num) hD) h.1 h.2
      exact ⟨sp, fun _ _ => ⟨h₁, h₂⟩⟩
    · exact ⟨tp, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose alt halt using hanchor
  have hE : ⌊min s (bandJoin k) * n⌋₊ ≤ ⌊bandJoin k * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
  have hE₀ : ⌊min s (bandJoin k) * n⌋₊ ≤ ⌊s * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))
  refine ⟨tp, htp, alt, ?_⟩
  exact coupledModel_of_physical (alt := alt) (by omega) hn hx hxS hmin hmiss hm hmn
    (le_trans (by unfold ownBound; norm_num) hD) hE hE₀ hsrc halt
    (outer_coupled_half hk hs hs' hn hmiss hxS hx hE hE₀ hsparse hth rfl hno)

end Erdos361.Reciprocal
