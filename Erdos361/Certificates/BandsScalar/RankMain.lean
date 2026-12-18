module

public import Erdos361.Certificates.BandsScalar.TraceMain
public import Erdos361.Certificates.BandsScalar.RankSound
public import Erdos361.Certificates.BandsScalar.RankData

/-! # The checked scalar profile, physical ranks, top branches and trims for each band -/

@[expose] public section

namespace Erdos361.Certificates.BandsScalar

/-- The numerical data and bounds used by the scalar semigroup proof. -/
structure ScalarBandWitness (k : ℕ) where
  /-- A common arity profile for the band. -/
  profile : Profile
  /-- The original list of affine cover branches. -/
  branches : List Branch
  /-- The top branch for a diverging index. -/
  diverging : Branch
  /-- The top branch for a bounded large index. -/
  fixedLarge : Branch
  /-- This group is an actual member of the affine cover data. -/
  dataMem : (k, branches) ∈ data
  /-- The diverging record belongs to the checked group. -/
  divergingMem : diverging ∈ branches
  /-- The bounded large record belongs to the checked group. -/
  fixedLargeMem : fixedLarge ∈ branches
  /-- Every member has its complete checked trace. -/
  branchTrace : ∀ b ∈ branches, BranchTrace k b (profileSmall profile) (profileLarge profile)
  /-- Every missing quotient is bounded by its corresponding arity cap. -/
  ownRanks : ∀ {h j d n : ℕ}, k ≤ h → (∀ q, 0 < q → q ≤ k+1 → q ∣ n) → ¬ d ∣ n →
    0 < d → 0 < j → h*(j-1)+2 ≤ d →
    (d < 2*k-2 → (j : ℝ)/d ≤ profileSmall profile h) ∧
    (2*k-2 ≤ d → (j : ℝ)/d ≤ profileLarge profile h)
  /-- Rectangle density in the diverging alternative. -/
  divergingCap : real diverging.cap = 1 / (k : ℝ)
  /-- Strip factor in the diverging alternative. -/
  divergingStrip : real diverging.strip = 1
  /-- The two bounded large factors are equal. -/
  fixedLargeStrip : real fixedLarge.strip = real fixedLarge.cap
  /-- Every remaining physical top rank is bounded by the fixed-large cap. -/
  fixedLargeRank : ∀ {j d n : ℕ}, (∀ q, 0 < q → q ≤ k+1 → q ∣ n) → ¬ d ∣ n →
    0 < d → 4 ≤ j → (j = 4 → 10*k/3 < d) → k*(j-1)+2 ≤ d → (j : ℝ)/d ≤ real fixedLarge.cap
  /-- The stored trim passes the quadratic and is to the right of the vertex. -/
  trimBounds : ∀ b ∈ branches, real (trimTheta k)*bandBaseline k ≤ real b.trim ∧
    (bandJoin k)^2 + real (trimTheta k)*bandBaseline k*real b.trim ≤
      (real b.trim)^2 + (1+bandJoin k)*bandBaseline k
  /-- The stored trim is between twice the baseline and the reciprocal upper cutoff. -/
  trimRange : ∀ b ∈ branches, 2*bandBaseline k ≤ real b.trim ∧ real b.trim ≤ 1 / (k : ℝ)
  /-- Every scale obeying the join trim inequality is covered. -/
  trimUpper : ∀ b ∈ branches, ∀ a : ℝ, a^2 ≤ (bandJoin k)^2 -
    (1+bandJoin k)*bandBaseline k + real (trimTheta k)*a*bandBaseline k → a ≤ real b.trim

/-- Every scalar band is supplied with its complete numerical witness. -/
theorem scalarBandWitness {k : ℕ} (hk : 18 ≤ k) (hk' : k ≤ 224) :
    Nonempty (ScalarBandWitness k) := by
  obtain ⟨bs, hdata⟩ := data_has_band hk hk'
  obtain ⟨p, hp, heq, hpok, htrace⟩ := data_has_profile hdata
  subst k
  rw [← ranks_traces] at hp
  obtain ⟨⟨m,p',bs'⟩, hm, heq⟩ := List.mem_map.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have hok := List.all_eq_true.mp ranks_ok _ hm
  change (ranksOK m p' && topsOK m p'.index bs') = true at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hRanks, hTop⟩ := hok
  unfold topsOK at hTop
  split at hTop
  swap
  · contradiction
  rename_i a b c
  simp only [Bool.and_eq_true] at hTop
  have hdiv := hTop.1.1.1.1.1.1.1.1
  have hstrip := hTop.1.1.1.1.1.1.1.2
  have heqcap := hTop.1.1.1.1.1.1.2
  have hfixed := hTop.1.1.1.1.1.2
  have htrim (z : Branch) (hz : z ∈ [a,b,c]) : trimOK p'.index z = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact hTop.1.1.2
    · exact hTop.1.2
    · exact hTop.2
  refine ⟨⟨p', [a,b,c], a, b, hdata, by simp, by simp, htrace, ?_, ?_, ?_, ?_, ?_,
    fun z hz => trimBounds_of_ok (htrim z hz), fun z hz => trimRange_of_ok (htrim z hz),
    fun z hz a ha => trimOK_sound (htrim z hz) ha⟩⟩
  · exact fun hh hdiv hm hd hj hr => ranksOK_sound hpok hRanks (by omega) hh hdiv hm hd hj hr
  · exact (same_real hdiv).trans (real_reciprocal _)
  · simpa [real, NQ.val_ofNat] using same_real hstrip
  · exact (same_real heqcap).symm
  · intro j d n hdiv hmiss hd hj h4 hr
    have hm' : ¬ d ∣ m := by
      simp only [ranksOK, Bool.and_eq_true, Nat.beq_eq] at hRanks
      rw [hRanks.1.1.1]
      exact fun hv => hmiss (hv.trans (rankMod_dvd hdiv))
    exact fixedTopOK_sound hfixed (by omega) hd hm' hj h4 hr

end Erdos361.Certificates.BandsScalar
