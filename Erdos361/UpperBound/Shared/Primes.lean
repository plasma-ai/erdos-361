module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Primes in short intervals, prime projection and reciprocal strips

Primes in short intervals follow from Mathlib's weak prime number theorem. Prime projection
reduces sets of naturals modulo a prime slightly larger than their spread and than the distance
of their sums from the target. Reduction is then injective on each set and keeps the target out
of the sumset, so Cauchy–Davenport bounds the total size. Reciprocal strips apply prime
projection to the members of the submonoids near each center. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

open OpenMathAgents (sumFinset)

/-- **Primes in short intervals.** -/
theorem shortIntervalPrimes : ShortIntervalPrimes := by
  intro η hη
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Nat.eventually_exists_prime_mem_Ioc hη)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨p, hp, hXp, hpX⟩ := hX₀ X hX
  exact ⟨p, hp, hXp, hpX⟩

/-- **Finite prime projection.** Nonempty sets of naturals whose spreads are below a prime `p`,
and whose sums all lie within `p` of a target `τ` outside their sumset, have total size at most
`p + k - 2`. -/
theorem card_sum_le_of_prime {k p τ : ℕ} (hp : p.Prime) (X : Fin k → Finset ℕ) (hk : 1 ≤ k)
    (hne : ∀ i, (X i).Nonempty) (hspread : ∀ i, ∀ x ∈ X i, ∀ x' ∈ X i, |(x' : ℤ) - x| < p)
    (hsum : ∀ f : Fin k → ℕ, (∀ i, f i ∈ X i) → |((∑ i, f i : ℕ) : ℤ) - τ| < p)
    (hτ : τ ∉ sumFinset X) :
    ∑ i, (X i).card ≤ p + k - 2 := by
  have := Fact.mk hp
  set Y : Fin k → Finset (ZMod p) := fun i => (X i).image (Nat.cast : ℕ → ZMod p) with hY
  have hcard (i : Fin k) : (Y i).card = (X i).card :=
    Finset.card_image_of_injOn fun x hx x' hx' hxx' =>
      ((ZMod.natCast_eq_natCast_iff x x' p).mp hxx').eq_of_abs_lt (hspread i x hx x' hx')
  have hmiss : (τ : ZMod p) ∉ sumFinset Y := by
    intro hmem
    obtain ⟨g, hg, hgsum⟩ := (OpenMathAgents.mem_sumFinset_iff Y _).mp hmem
    choose f hf hfg using fun i => Finset.mem_image.mp (hg i)
    have hcong : (∑ i, f i : ℕ) ≡ τ [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, ← hgsum]
      push_cast
      exact Finset.sum_congr rfl fun i _ => hfg i
    have := hcong.eq_of_abs_lt (by rw [abs_sub_comm]; exact hsum f hf)
    exact hτ ((OpenMathAgents.mem_sumFinset_iff X τ).mpr ⟨f, hf, this⟩)
  have hle : (sumFinset Y).card ≤ p - 1 := by
    have hsub : sumFinset Y ⊆ Finset.univ.erase (τ : ZMod p) := fun z hz =>
      Finset.mem_erase.mpr ⟨fun h => hmiss (h ▸ hz), Finset.mem_univ z⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at this
  have hcd := cauchyDavenportMulti p k Y hk fun i => (hne i).image _
  simp only [hcard] at hcd
  have hp2 := hp.two_le
  have hk' : k ≤ ∑ i, (X i).card := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i, (X i).card := Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hne i)
  rcases min_le_iff.mp (hcd.trans hle) with h | h <;> omega

/-- **Prime projection.** -/
theorem primeProjection : PrimeProjection := by
  intro l k X lo hi θ τ τ₀ hl hk hlohi hθ hX hτ hmiss hdiam ε hε
  set R := max (∑ j, hi j - τ₀) (τ₀ - ∑ j, lo j) with hR
  have hR0 : 0 ≤ R := by
    have := hdiam ⟨0, hk⟩
    have := hlohi ⟨0, hk⟩
    linarith
  set η := min 1 (ε / (2 * (R + 2))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (R + 2) ≤ ε / 2 := by
    calc η * (R + 2) ≤ ε / (2 * (R + 2)) * (R + 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = ε / 2 := by field_simp
  have hfac : (1 + η) * (R + η) ≤ R + ε / 2 := by
    have : η * η ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0.le
    linarith
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have hprime := (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (by linarith : 0 < R + η)).mono_left hl).eventually (Nat.eventually_exists_prime_mem_Ioc hη0)
  filter_upwards [hprime, hθ.eventually (gt_mem_nhds (by positivity : 0 < η / (2 * (k + 1)))),
    Metric.tendsto_nhds.mp hτ (η / 2) (by positivity),
    ((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).mono_left hl).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 2)),
    hl (eventually_gt_atTop 0), eventually_all.mpr hX, hmiss] with n hpn hθn hτn hkn hn hXn hmn
  obtain ⟨p, hp, hpl, hpu⟩ := hpn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hn'] at hθn hkn
  rw [Real.dist_eq, abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_comm, div_lt_iff₀ hn',
    lt_div_iff₀ hn'] at hτn
  obtain ⟨hτhi, hτlo⟩ := hτn
  have hθ2 : θ n < η / 2 * n := by
    have : η / (2 * (k + 1)) ≤ η / 2 :=
      div_le_div_of_nonneg_left hη0.le (by norm_num) (by linarith)
    nlinarith
  have hkθ : (k : ℝ) * θ n ≤ η / 2 * n := by
    have h₁ : (k : ℝ) * θ n ≤ k * (η / (2 * (k + 1)) * n) :=
      mul_le_mul_of_nonneg_left hθn.le (Nat.cast_nonneg k)
    have h₂ : (k : ℝ) * (η / (2 * (k + 1)) * n) ≤ η / 2 * n := by
      rw [show (k : ℝ) * (η / (2 * (k + 1)) * n) = k / (k + 1) * (η / 2 * n) by
        field_simp]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hk0).mpr (by linarith))
    linarith
  have hsumhi (f : Fin k → ℕ) (hf : ∀ i, f i ∈ X i n) :
      (∑ i, (f i : ℝ)) ≤ (∑ i, hi i) * n + k * θ n := by
    calc ∑ i, (f i : ℝ) ≤ ∑ i, (hi i * n + θ n) :=
          Finset.sum_le_sum fun i _ => ((hXn i).2 (f i) (hf i)).2
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have hsumlo (f : Fin k → ℕ) (hf : ∀ i, f i ∈ X i n) :
      (∑ i, lo i) * n - k * θ n ≤ ∑ i, (f i : ℝ) := by
    calc (∑ i, lo i) * n - k * θ n = ∑ i, (lo i * n - θ n) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i, (f i : ℝ) := Finset.sum_le_sum fun i _ => ((hXn i).2 (f i) (hf i)).1
  have hRhi := mul_le_mul_of_nonneg_right (le_max_left (∑ j, hi j - τ₀) (τ₀ - ∑ j, lo j)) hn'.le
  have hRlo := mul_le_mul_of_nonneg_right (le_max_right (∑ j, hi j - τ₀) (τ₀ - ∑ j, lo j)) hn'.le
  have hcore := card_sum_le_of_prime hp (fun i => X i n) hk (fun i => (hXn i).1)
    (fun i x hx x' hx' => by
      have hb := (hXn i).2 x hx
      have hb' := (hXn i).2 x' hx'
      have hd := mul_le_mul_of_nonneg_right (hdiam i) hn'.le
      have key : |(x' : ℝ) - x| < p := by
        rw [abs_sub_lt_iff]
        constructor <;> nlinarith
      exact_mod_cast key)
    (fun f hf => by
      have h₁ := hsumhi f hf
      have h₂ := hsumlo f hf
      have key : |((∑ i, f i : ℕ) : ℝ) - τ n| < p := by
        push_cast
        rw [abs_sub_lt_iff]
        constructor <;> nlinarith
      exact_mod_cast key)
    hmn
  have hcard : (∑ i, ((X i n).card : ℝ)) ≤ p + k := by
    have := hcore.trans (Nat.sub_le (p + k) 2)
    exact_mod_cast this
  rw [div_le_iff₀ hn']
  have := mul_le_mul_of_nonneg_right hfac hn'.le
  nlinarith

/-- **Reciprocal strips.** -/
theorem reciprocalStrips : ReciprocalStrips := by
  classical
  intro U S P a k c R hP hk hc hR0 hR hwit
  have hl := hP.le_atTop
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ξ := η / (2 * k) with hξ
  have hξ0 : 0 < ξ := by positivity
  have hkξ : (k : ℝ) * ξ = η / 2 := by
    rw [hξ]
    field_simp
  -- The members of `S n` in the strip `[c i - R i - ξ, c i + R i + ξ]`, scaled by `n`.
  set X : Fin k → ℕ → Finset ℕ := fun i n => (Finset.range (⌊(c i + R i + ξ) * n⌋₊ + 1)).filter
    (fun z => (c i - R i - ξ) * n ≤ z ∧ z ∈ S n) with hXdef
  have hsumc (t : ℝ) : ∑ j, (c j + R j + t) = 1 + ∑ j, R j + k * t := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsumc' (t : ℝ) : ∑ j, (c j - R j - t) = 1 - ∑ j, R j - k * t := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hc, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hmax : max (∑ j, (c j + R j + ξ) - 1) (1 - ∑ j, (c j - R j - ξ)) = ∑ j, R j + k * ξ := by
    rw [hsumc, hsumc']
    ring_nf
    exact max_self _
  have hproj := primeProjection U k X (fun i => c i - R i - ξ) (fun i => c i + R i + ξ)
    (fun _ => 0) (fun n => n) 1 hl (by omega) (fun i => by linarith [hR0 i])
    (by simp)
    (fun i => by
      obtain ⟨z, ζ, hzS, hzt, hζlo, hζhi⟩ := hwit i
      have hζ0 : 0 ≤ ζ := ge_of_tendsto hzt (Eventually.of_forall fun n => by positivity)
      filter_upwards [hzS, hzt.eventually (Ioo_mem_nhds (by linarith : c i - R i - ξ < ζ)
        (by linarith : ζ < c i + R i + ξ)), hl (eventually_gt_atTop 0)] with n hzn hzr hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      obtain ⟨hzr₁, hzr₂⟩ := hzr
      rw [lt_div_iff₀ hn'] at hzr₁
      rw [div_lt_iff₀ hn'] at hzr₂
      refine ⟨⟨z n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor hzr₂.le)), hzr₁.le, hzn⟩⟩, fun x hx => ?_⟩
      obtain ⟨hxr, hxlo, -⟩ := Finset.mem_filter.mp hx
      refine ⟨by simpa using hxlo, ?_⟩
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hxr)
      have hfl := Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n) :
        0 ≤ (c i + R i + ξ) * n)
      have : (x : ℝ) ≤ ⌊(c i + R i + ξ) * n⌋₊ := by exact_mod_cast this
      linarith)
    (by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hl (eventually_gt_atTop 0)] with n hn
      exact (div_self (by positivity)).symm)
    (by
      filter_upwards [hP.omits] with n hn hmem
      obtain ⟨f, hf, hfsum⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hmem
      have hsumS : ∑ i, f i ∈ S n :=
        AddSubmonoid.sum_mem _ fun i _ => (Finset.mem_filter.mp (hf i)).2.2
      rw [hfsum] at hsumS
      exact hn hsumS)
    (fun i => by
      rw [hmax]
      have := Finset.single_le_sum (fun j _ => hR0 j) (Finset.mem_univ i)
      nlinarith [hR i])
    (η / 2) (by positivity)
  rw [hmax] at hproj
  -- The members counted by the profile in each strip lie in `X i n`.
  have hcount : ∀ᶠ n in (U : Filter ℕ), ∑ i, (prefixDensity (S n) n (c i + R i + ξ) -
      prefixDensity (S n) n (c i - R i - ξ)) ≤ ∑ j, R j + k * ξ + η / 2 := by
    filter_upwards [hproj, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine le_trans ?_ hn
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold prefixDensity
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have hAB : ⌊(c i - R i - ξ) * n⌋₊ ≤ ⌊(c i + R i + ξ) * n⌋₊ :=
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by linarith [hR0 i]) hn'.le)
    rw [semigroupPrefixCard_eq_add (S n) hAB, Nat.cast_add, add_sub_cancel_left]
    refine Nat.cast_le.mpr (Finset.card_le_card fun z hz => ?_)
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_Ioc.mp hzI
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hz₂), ?_, hzS⟩
    have := Nat.lt_floor_add_one ((c i - R i - ξ) * n)
    have : (⌊(c i - R i - ξ) * n⌋₊ : ℝ) + 1 ≤ z := by exact_mod_cast hz₁
    linarith
  have hlim := le_of_tendsto (tendsto_finsetSum _ fun i _ =>
    (hP.tendsto (c i + R i + ξ)).sub (hP.tendsto (c i - R i - ξ))) hcount
  have hmono := profile_monotone hP.toIsProfile
  calc ∑ i, (P (c i + R i) - P (c i - R i))
      ≤ ∑ i, (P (c i + R i + ξ) - P (c i - R i - ξ)) := Finset.sum_le_sum fun i _ => by
        have := hmono (by linarith : c i + R i ≤ c i + R i + ξ)
        have := hmono (by linarith : c i - R i - ξ ≤ c i - R i)
        linarith
    _ ≤ ∑ j, R j + η := by linarith

end Erdos361.Shared
