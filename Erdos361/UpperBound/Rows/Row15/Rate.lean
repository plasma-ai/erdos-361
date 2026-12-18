module

public import Erdos361.UpperBound.Rows.T2.ProjectedPower
public import Erdos361.Certificates.Row15Rates.Data
import Erdos361.Certificates.Row15Rates.Sound
import Erdos361.Certificates.P8Low.OrderNine
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Kneser
import Erdos361.UpperBound.Rows.Row15.OrderSeven
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Projected window rates between the fifth and the quarter -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row15

open T2 (PowerQuotient exists_powerQuotient constant_sumFinset)
open Certificates.Row15Rates (correction physicalException orderNineException)

/-- The certified support proportion of an ordinary projected power of arity four through twenty. -/
noncomputable def rho (h : ℕ) : ℝ := (Certificates.Row15Rates.rho h).val

/-- Excess in either physical order-seven case exceeds a quarter of a period. -/
theorem quarter_le_rho {h : ℕ} (hh : h = 4 ∨ h = 5) : (1 / 4 : ℝ) ≤ rho h := by
  have hq : (1 / 4 : ℚ) ≤ (Certificates.Row15Rates.rho h).val := by
    rcases hh with rfl | rfl <;> decide +kernel
  simpa only [rho, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hq

private theorem correctedRank {S : AddSubmonoid ℕ} {n x T h e : ℕ} {C : Finset (ZMod e)}
    (Q : PowerQuotient S n x T h e C) (h60 : 60 ∣ n) (hh : 4 ≤ h) :
    h * C.card + 2 + correction h e ≤ e + h := by
  cases hh₂ : Nat.beq (Nat.mod h 2) 0
  · simpa only [correction, hh₂, Bool.cond_false, add_zero] using Q.rank
  · let _ : NeZero e := ⟨Q.order_pos.ne'⟩
    have hhD := Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hh₂)
    obtain ⟨k, hk⟩ := hhD
    have hkk : h = k + k := by omega
    have hpart := Q.partial_rank k (by omega) (by omega)
    have hmiss : (n : ZMod e) ∉ (k • C) + (k • C) := by
      rw [← add_nsmul, ← hkk]
      exact Q.omits
    have hhalf := Shared.halfWordZMod e n (k • C) hmiss
    have hprod : h * C.card = 2 * (k * C.card) := by rw [hk, Nat.mul_assoc]
    rw [hprod]
    cases he₂ : Nat.beq (Nat.mod e 2) 0
    · have heOdd : Odd e := by
        rcases Nat.even_or_odd e with hev | hod
        · have hdiv := Nat.dvd_iff_mod_eq_zero.mp (even_iff_two_dvd.mp hev)
          have hflag : Nat.beq (Nat.mod e 2) 0 = true := Nat.beq_eq.mpr hdiv
          exact (Bool.false_ne_true (he₂.symm.trans hflag)).elim
        · exact hod
      have hc := hhalf.1 heOdd
      simp only [correction, hh₂, he₂, Bool.cond_true, Bool.cond_false]
      omega
    · have heEven := even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp he₂))
      have hnEven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans h60)
      have hc := hhalf.2 heEven hnEven
      simp only [correction, hh₂, he₂, Bool.cond_true]
      omega

private theorem orderNine_rank {n h : ℕ} {C : Finset (ZMod 9)} (h60 : 60 ∣ n) (hne : ¬ 9 ∣ n)
    (hh : 6 ≤ h) (hC : 0 ∈ C) (hmiss : (n : ZMod 9) ∉ h • C) : C.card ≤ 1 := by
  have hmod₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 60).trans h60)
  have hmod₉ : n % 9 ≠ 0 := fun h => hne (Nat.dvd_of_mod_eq_zero h)
  have hnmod : n % 9 = 3 ∨ n % 9 = 6 := by omega
  have hb : (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
    rw [← ZMod.natCast_mod n 9]
    rcases hnmod with h | h
    · exact Or.inl (congrArg (fun m : ℕ => (m : ZMod 9)) h)
    · exact Or.inr (congrArg (fun m : ℕ => (m : ZMod 9)) h)
  have hsub : C ⊆ {0} := by
    intro r hr
    by_contra hr₀
    have hr' : r ≠ 0 := fun h => hr₀ (h ▸ Finset.mem_singleton_self _)
    obtain ⟨k, _, hk, hhit⟩ := Certificates.P8Low.orderNine_directHit r (n : ZMod 9) hr' hb
    have hk' := nsmul_mem_sumFinset hC hr (hk.trans hh)
    rw [constant_sumFinset] at hk'
    exact hmiss (hhit ▸ hk')
  simpa using Finset.card_le_card hsub

private theorem density_of_rank {S : AddSubmonoid ℕ} {n x T h e : ℕ} {C : Finset (ZMod e)}
    (Q : PowerQuotient S n x T h e C) {r : ℝ} (hC : (C.card : ℝ) ≤ e * r) :
    ((rowResidues S x T).card : ℝ) ≤ r * x := by
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr Q.order_pos
  apply le_of_mul_le_mul_right _ heR
  calc
    _ ≤ (C.card : ℝ) * x := by exact_mod_cast Q.capacity
    _ ≤ (e * r) * x := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
    _ = _ := by ring

/-- At an actual target the projected prefix satisfies its certified rate, or gives the
full two-label order-seven witness used for the physical charge. -/
theorem projectedPower_rate_or_exception {S : AddSubmonoid ℕ} {n x T h : ℕ}
    (h60 : 60 ∣ n) (hxS : x ∈ S) (hx : 0 < x) (hn : n ∉ S)
    (hl : 4 ≤ h) (hu : h ≤ 20) (hbudget : h * T + 1 ≤ n + x) :
    ((rowResidues S x T).card : ℝ) ≤ rho h * x ∨
      ∃ C : Finset (ZMod 7), (h = 4 ∨ h = 5) ∧ PowerQuotient S n x T h 7 C ∧
        C.card = 2 ∧ rho h * x < (rowResidues S x T).card := by
  by_cases hbound : ((rowResidues S x T).card : ℝ) ≤ rho h * x
  · exact Or.inl hbound
  have hex := lt_of_not_ge hbound
  obtain ⟨e, C, Q⟩ := exists_powerQuotient hxS hx hn (by omega) hbudget
  have hno : ¬ e ∣ 60 := fun hd => Q.omits_order (hd.trans h60)
  have he := A10.seven_le_of_not_dvd_sixty Q.order_pos hno
  have hC := Finset.card_pos.mpr ⟨0, Q.zero⟩
  cases hp : physicalException h e
  · have h9 (hcase : orderNineException h e = true) : C.card ≤ 1 := by
      obtain ⟨rfl, hkind⟩ := Certificates.Row15Rates.orderNineException_iff.mp hcase
      exact orderNine_rank h60 Q.omits_order (by omega) Q.zero Q.omits
    have hout := Certificates.Row15Rates.rank_le_rate hl hu he hC hno hp h9 (correctedRank Q h60 hl)
    have hout' : (C.card : ℝ) ≤ e * rho h := by simpa only [rho] using hout
    exact (hbound (density_of_rank Q hout')).elim
  · obtain ⟨rfl, hkind⟩ := Certificates.Row15Rates.physicalException_iff.mp hp
    have hrank := Q.rank
    have hupper : C.card ≤ 2 := by rcases hkind with rfl | rfl <;> omega
    have hlower : 2 ≤ C.card := by
      by_contra! hsmall
      have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
      have hh₇ : (h : ℝ) ≤ 7 := by exact_mod_cast (show h ≤ 7 by omega)
      have hbase := Certificates.Row15Rates.one_div_le_rate hl hu
      have hcomp : (1 / 7 : ℝ) ≤ 1 / (h : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hhR hh₇
      have hsmallR : (C.card : ℝ) ≤ 1 := by exact_mod_cast (show C.card ≤ 1 by omega)
      have hseal : (C.card : ℝ) ≤ (7 : ℝ) * rho h := by
        unfold rho
        linarith
      exact hbound (density_of_rank Q (by simpa only [Nat.cast_ofNat] using hseal))
    exact Or.inr ⟨C, hkind, Q, le_antisymm hupper hlower, hex⟩

/-- A standing profile exceeding its projected rate supplies a fixed order-seven support
along the inward-rounded sample cutoffs. -/
theorem exists_power_exception_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a) (ht : 0 ≤ t)
    (hl : 4 ≤ h) (hu : h ≤ 20) (hbudget : (h : ℝ) * t ≤ 1 + a)
    (hex : rho h * a < windowMass P a t) :
    ∃ (T : ℕ → ℕ) (C : Finset (ZMod 7)), Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) ∧
      (h = 4 ∨ h = 5) ∧ C.card = 2 ∧
      ∀ᶠ n in U, h * T n + 1 ≤ n + leastPositive (S n) ∧
        PowerQuotient (S n) n (leastPositive (S n)) (T n) h 7 C ∧
        rho h * leastPositive (S n) < (rowResidues (S n) (leastPositive (S n)) (T n)).card := by
  let x (n : ℕ) := leastPositive (S n)
  let i : Fin h := ⟨0, by omega⟩
  have hx := leastPositive_actualPeriod hP ha
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨T, _, hT, hbud, hsame, hmass⟩ := Shared.inwardTrim U S P x a (fun n => n) 1 h (fun _ => t)
    hP.toIsProfile hx hone (by linarith) (fun _ => ht) (by simpa [nsmul_eq_mul] using hbudget)
  have hTbud : ∀ᶠ n in U, h * T i n + 1 ≤ n + x n := by
    filter_upwards [hbud] with n hn
    have heq (j : Fin h) : T j n = T i n := le_antisymm (hsame j i le_rfl n) (hsame i j le_rfl n)
    simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hn
  have hex' := (hx.tendsto.const_mul (rho h)).eventually_lt (hmass i) hex
  have hQ : ∀ᶠ n in U, ∃ C : Finset (ZMod 7), (h = 4 ∨ h = 5) ∧ C.card = 2 ∧
      h * T i n + 1 ≤ n + x n ∧ PowerQuotient (S n) n (x n) (T i n) h 7 C ∧
      rho h * x n < (rowResidues (S n) (x n) (T i n)).card := by
    filter_upwards [hex', hTbud, hS, hx.mem, hP.omits, hP.le_atTop (eventually_gt_atTop 0)]
      with n hn hb hdiv hxn hnot hn₀
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    change rho h * ((x n : ℝ) / n) < (rowResidues (S n) (x n) (T i n)).card / n at hn
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hnR] at hn
    rcases projectedPower_rate_or_exception hdiv.1 hxn hdiv.2 hnot hl hu hb with hle | hexception
    · exact (hle.not_gt hn).elim
    · obtain ⟨C, hh, hQ, hcard, hlarge⟩ := hexception
      exact ⟨C, hh, hcard, hb, hQ, hlarge⟩
  obtain ⟨C, hC⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hQ
  obtain ⟨_, hh, hcard, -, -, -⟩ := hC.exists
  exact ⟨T i, C, hT i, hh, hcard, hC.mono fun _ hn => hn.2.2⟩

/-- Above the row benchmark, every admissible projected window has its certified rate. -/
theorem window_le_rate {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} {h : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n)) (ha : 0 < a)
    (hlo : 5 / 24 ≤ s) (hhi : s ≤ 37 / 150) (hexcess : (2 * s - 1 / 6) / 7 < P s)
    (ht : 0 ≤ t) (hl : 4 ≤ h) (hu : h ≤ 20) (hbudget : (h : ℝ) * t ≤ 1 + a) :
    windowMass P a t ≤ rho h * a := by
  by_contra! hlarge
  obtain ⟨T, C, hT, hkind, hcard, hraw⟩ := exists_power_exception_of_excess hP hS ha ht hl hu hbudget hlarge
  obtain ⟨n, hn⟩ := hraw.exists
  have hquarter := quarter_le_rho hkind
  apply hexcess.not_ge
  refine orderSeven_exception hP (hS.mono fun _ hn => hn.2) ha hlo hhi ht hl hbudget hT hn.2.1.zero
    hcard (hraw.mono fun n hn => ?_)
  have hx := mul_le_mul_of_nonneg_right hquarter (show (0 : ℝ) ≤ leastPositive (S n) by positivity)
  refine ⟨hn.2.1.order_dvd, hn.2.1.projection, hn.2.1.omits, ?_⟩
  linarith [hn.2.2]

end Erdos361.Row15
