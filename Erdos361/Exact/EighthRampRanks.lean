module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.Rows.Row22.RampRankCap
import all Erdos361.UpperBound.Rows.Row22.Ranks
import Erdos361.Certificates.Row22Ranks.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict rank comparisons on the order-eleven ramp above three eighths

The tail height is strictly below the height used in the rank certificates.
For a paired rank this already saves mass. If every rank is unpaired, either
there are too few labels or the last rank admits an eightfold repeat test.
That test makes the deficit strict without changing the certified bound.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.Row22Ranks

/-- For ranks at least one seventh of the order, eight repeats pass the
rank test in every quotient that can miss a multiple of 105. -/
private theorem eighth_repeat {e j : ℕ} (he : 17 ≤ e) (hodd : Odd e) (hj : e ≤ 7 * j) :
    ClassRepeatRankOK 105 e j 8 := by
  intro d hd
  obtain ⟨-, hdvd, hmiss⟩ := Finset.mem_filter.mp hd
  have h9 : 9 ≤ d := by
    obtain ⟨m, hm⟩ := Odd.of_dvd_nat hodd hdvd
    by_contra! h
    have hd' : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by omega
    rcases hd' with rfl | rfl | rfl | rfl <;> exact hmiss (by decide)
  have hfloor : d / 7 ≤ j * d / e := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < e)).mpr
    calc
      _ ≤ d / 7 * (7 * j) := Nat.mul_le_mul_left _ hj
      _ = d / 7 * 7 * j := (Nat.mul_assoc _ _ _).symm
      _ ≤ d * j := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = _ := Nat.mul_comm _ _
  unfold halfSupportRank
  split <;> omega

private def eighthArity (e : ℕ) (k : ℕ → ℕ) (j : ℕ) : ℕ :=
  if e ≤ 7 * j ∧ (k j = 0 ∨ 8 < k j) then 8 else k j

private theorem eighth_cost {e j : ℕ} {H C lo : ℝ} (k : ℕ → ℕ) (hj : e ≤ 7 * j)
    (hlo : 0 ≤ lo) (hbase : lo < (1 - C) / 8) (hHC : H < C) :
    max lo ((1 - C) / (k j : ℝ)) < max lo ((1 - H) / (eighthArity e k j : ℝ)) := by
  have hk : 0 < eighthArity e k j ∧ eighthArity e k j ≤ 8 ∧
      (k j = 0 ∨ eighthArity e k j ≤ k j) := by
    unfold eighthArity
    split <;> omega
  have hk₀ : 0 < (eighthArity e k j : ℝ) := Nat.cast_pos.mpr hk.1
  have hC : 0 ≤ 1 - C := by linarith
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply lt_of_le_of_lt _ (div_lt_div_of_pos_right (sub_lt_sub_left hHC 1) hk₀)
  apply max_le
  · exact hbase.le.trans (div_le_div_of_nonneg_left hC hk₀ (by exact_mod_cast hk.2.1))
  · rcases hk.2.2 with hz | hz
    · rw [hz, Nat.cast_zero, div_zero]
      exact div_nonneg hC hk₀.le
    · exact div_le_div_of_nonneg_left hC hk₀ (by exact_mod_cast hz)

/-- Strict comparison with a certified envelope at a higher tail. -/
private theorem eighth_envelope_lt {e ν Q : ℕ} {s lo H C : ℝ} (k : ℕ → ℕ)
    (he : 17 ≤ e) (hl : 91 / 240 ≤ s) (hu : s ≤ 27 / 70)
    (hlo : 0 ≤ lo) (hbase : lo < (1 - C) / 8) (hHC : H < C)
    (hnum : boundedRankReceiverEnvelope s lo C e ν Q k ≤ (4 * s - 3 / 5) / 11) :
    boundedRankReceiverEnvelope s lo H e ν Q (eighthArity e k) < (4 * s - 3 / 5) / 11 := by
  let r := unpairedRankCount ν Q
  have hr : r ≤ ν := min_le_left _ _
  have he₀ : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  by_cases hν : e ≤ 7 * ν
  · apply lt_of_lt_of_le _ hnum
    unfold boundedRankReceiverEnvelope
    apply (div_lt_div_iff_of_pos_right he₀).mpr
    have hcost (j : ℕ) (_ : j ∈ Finset.Icc 1 r) :
        s - max lo ((1 - H) / (eighthArity e k j : ℝ)) ≤ s - max lo ((1 - C) / (k j : ℝ)) := by
      rcases le_or_gt e (7 * j) with hj | hj
      · exact sub_le_sub_left (eighth_cost k hj hlo hbase hHC).le _
      · rw [eighthArity, ite_eq_right (fun h => hj.not_ge h.1)]
        exact sub_le_sub_left (max_le_max le_rfl
          (div_le_div_of_nonneg_right (by linarith only [hHC]) (Nat.cast_nonneg _))) _
    rcases eq_or_lt_of_le hr with hr' | hr'
    · have hj : ν ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, hr'.ge⟩
      have hsum := Finset.sum_lt_sum hcost
        ⟨ν, hj, sub_lt_sub_left (eighth_cost k hν hlo hbase hHC) s⟩
      exact add_lt_add_of_lt_of_le (add_lt_add_right hsum _) (by
        change ((ν - r : ℕ) : ℝ) * _ ≤ ((ν - r : ℕ) : ℝ) * _
        rw [hr', Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul])
    · have hp : max lo ((1 - C) / 2) < max lo ((1 - H) / 2) := by
        apply lt_of_lt_of_le _ (le_max_right _ _)
        apply max_lt <;> linarith
      exact add_lt_add_of_le_of_lt (add_le_add le_rfl (Finset.sum_le_sum hcost))
        (mul_lt_mul_of_pos_left (sub_lt_sub_left hp s) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr')))
  · have hsum : (∑ j ∈ Finset.Icc 1 r, (s - max lo ((1 - H) / (eighthArity e k j : ℝ)))) ≤
        (r : ℝ) * s := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.sum_le_sum (s := Finset.Icc 1 r) (fun j _ =>
          sub_le_self s (hlo.trans (le_max_left lo ((1 - H) / (eighthArity e k j : ℝ)))))
    have hpair := mul_le_mul_of_nonneg_left
      (sub_le_self s (hlo.trans (le_max_left lo ((1 - H) / 2)))) (Nat.cast_nonneg (α := ℝ) (ν - r))
    unfold boundedRankReceiverEnvelope
    apply (div_lt_iff₀ he₀).mpr
    have hν' : 7 * (ν : ℝ) < e := by exact_mod_cast lt_of_not_ge hν
    have he' : (17 : ℝ) ≤ e := by exact_mod_cast he
    have hscore : ((ν : ℝ) + 1) * s < (4 * s - 3 / 5) / 11 * e := by
      have h₁ := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ ν + (1 : ℝ))
      have h₂ := mul_le_mul_of_nonneg_right hl he₀.le
      linarith only [h₁, h₂, hν', he']
    change s - lo + _ + ((ν - r : ℕ) : ℝ) * _ < _
    rw [Nat.cast_sub hr] at hpair ⊢
    dsimp only [r] at hsum hpair ⊢
    linarith only [hlo, hsum, hpair, hscore]

/-- An odd saturated pair of order 17 to 199 cannot have all its tails
strictly below the corresponding class ceiling at equality. -/
theorem eighth_ramp_ranks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s)
    {C₀ a₀ H : ℝ} {e : ℕ} {b : ZMod e} {T : Finset (ZMod e)}
    (hcell : (C₀, a₀) ∈ T7.rampCells ∨ C₀ = 5 / 12 ∧ a₀ = 0) (ha : a₀ ≤ a)
    (hodd : Odd e) (he : 17 ≤ e) (h199 : e ≤ 199) (hb₀ : b ≠ 0)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b) (hH : 0 ≤ H) (hHC : H < C₀)
    (htail : ∀ c ∈ T, LabelTail U S e c H) : False := by
  have hmem : (C₀, a₀) ∈ rankClasses.map (fun p => ((p.2.val : ℝ), (p.1.val : ℝ))) := by
    rw [Row22.rankClasses_values]
    rcases hcell with h | ⟨rfl, rfl⟩
    · exact List.mem_cons_of_mem _ h
    · exact List.mem_cons_self
  obtain ⟨⟨lo, C⟩, hLC, hval⟩ := List.mem_map.mp hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hval
  obtain ⟨hCs, hbase, hcut⟩ := Row22.rankClass_bounds hLC
  have hlo : (0 : ℝ) ≤ lo.val := by exact_mod_cast lo.val_nonneg
  have hlo' : (lo.val : ℝ) < (1 - C.val) / 8 := by
    simp only [rankClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hLC
    rcases hLC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [NQ.val, NQ.den]
  have h105 : ∀ᶠ n : ℕ in U, 105 ∣ n :=
    D.hD.mono fun _ hn => (by decide : 105 ∣ 420).trans hn
  have hmiss : ¬ e ∣ 105 := by
    intro hd
    obtain ⟨n, hn, hnc⟩ := (hb.and h105).exists
    exact hb₀ (hn.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hnc)))
  obtain ⟨i, rfl, hq, hrep, hpair, hnum⟩ := boundedEnvelope hLC D.hl D.hu he h199 hodd hmiss
  let F (ν : ℕ) := boundedRankReceiverEnvelope s lo.val H i.e ν i.q0 (eighthArity i.e i.arity)
  obtain ⟨ν, hν, hmax⟩ := Finset.exists_max_image (Finset.Iic ((i.e - 1) / 2)) F
    ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
  have hlt : F ν < P s := by
    rw [D.hm]
    exact eighth_envelope_lt i.arity he D.hl D.hu hlo hlo' hHC (hnum ν (Finset.mem_Iic.mp hν))
  apply hlt.not_ge
  refine profile_le_of_halfSupport_boundedRankCaps D.hP (by linarith [D.hl]) (by linarith [D.hu])
    ha (hbase.trans (hcut.trans D.hl)) hH (by linarith [D.hu]) hb h105 T hT₀ hT htail
    (eighthArity i.e i.arity) hq ?_ hpair (fun j hj => hmax j (Finset.mem_Iic.mpr hj))
  intro j hj hk
  unfold eighthArity at hk ⊢
  split at hk
  next h =>
    rw [ite_eq_left h]
    exact eighth_repeat he hodd h.1
  next h =>
    rw [ite_eq_right h]
    exact hrep j hj hk

end Erdos361.Reciprocal
