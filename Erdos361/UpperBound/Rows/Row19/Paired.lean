module

public import Erdos361.UpperBound.Rows.Row19.Assembly
public import Erdos361.UpperBound.Rows.Row19.PairedSmall
public import Erdos361.UpperBound.Rows.Row19.ReceiverWindows
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.Anchors.LiteralConductorChecked
import Erdos361.UpperBound.Anchors.ReceiverComplete
import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 19 at minimum scales `1/45` to `23/625`

The paired cap is `3/11`. Two windows above the cap leave less than one fiber of holes at an
exceptional order. At the conductor orders and at orders 18, 25 and 27 the two zero fibers
then give a whole-phase tail from `(1 + a)/4 - a`, which is at most `1/4`, and at most `7/30`
where the literal conductor bound applies. At orders 39 and 51 the excess gives the A14
receiver branch, whose margin excludes it. Ranks 5, 7, 9, 10 and 11 at orders 16, 24, 32, 36
and 40 are excluded literally. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row19

/-- **A14 on an excess.** Receiver data at order 39 or 51 for eventually every target, at the
trims of `t` and `(1 + a)/4 - t`, exclude an excess over the ramp. -/
theorem receiverWindow_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} {e : ℕ} {T₁ T₂ : ℕ → ℕ} (hP : StandingProfile U S P a) (he : e = 39 ∨ e = 51)
    (ha : 1 / 45 ≤ a) (ha' : a ≤ 1 / 25) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 (quarterBudget a - t)))
    (hexcess : ramp s < P s)
    (hwin : ∀ᶠ n in U, ∃ A B v,
      ReceiverWindow (S n) n (leastPositive (S n)) (T₁ n) (T₂ n) e A B v) : False := by
  classical
  have : NeZero e := ⟨by omega⟩
  have he₀ : 0 < e := by omega
  have ha₀ : 0 < a := by linarith
  unfold quarterBudget at htη htH hT₂
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha₀)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hxS : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n := by
    filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩
  obtain ⟨⟨A, B, v⟩, hABv⟩ := (Ultrafilter.eventually_exists_iff
    (P := fun p n => ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e p.1 p.2.1 p.2.2)).mp
    (hwin.mono fun n ⟨A, B, v, h⟩ => ⟨(A, B, v), h⟩)
  change ∀ᶠ n in U, ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e A B v at hABv
  obtain ⟨n₀, -, -, -, h0, hBA, hrank, hmiss, haper, -⟩ := hABv.exists
  have hnum : Anchors.receiverDeficitNumerator e ≤ 4 := by
    rcases he with rfl | rfl <;> decide
  have hat : a ≤ t := by
    refine le_of_tendsto_of_tendsto hx.tendsto hT₁ ?_
    filter_upwards [hABv] with n h
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2.1) (Nat.cast_nonneg n)
  have hcost {T : ℕ → ℕ} {w : ℝ} (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 w)) {c : ZMod e}
      (hholes : ∀ᶠ n in U, 11 * windowHoles (S n) (x n) e (T n) c ≤
        Anchors.receiverDeficitNumerator e * (x n / e)) : LabelCost U S e c w := by
    obtain ⟨m, hm, hmw⟩ := labelCost_of_halfFullWindow (S := S) hP.le_atTop he₀ hx.tendsto hT (c := c)
      (by
        filter_upwards [hABv, hholes, hx₀] with n h hn hxn
        have hq : 0 < x n / e := Nat.div_pos (Nat.le_of_dvd hxn h.1) he₀
        have hf := Shared.card_windowFiber_le_div (S := S n) he₀ h.1 (T n) c
        have hnq := Nat.mul_le_mul_right (x n / e) hnum
        unfold windowHoles at hn
        exact ⟨h.1, by omega⟩)
    refine ⟨m, hm, fun ε hε => ?_⟩
    filter_upwards [hmw ε hε] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  have hbranch : Anchors.ReceiverBranch U S e v A B a t ((1 + a) / 4 - t) :=
    Anchors.receiverBranch_of_windowHoles (x := x) he hP.le_atTop ha₀.le hat (by linarith) hxS
      hx.tendsto hT₁ hT₂ (hABv.mono fun _ h => h.1) (hABv.mono fun _ h => h.2.2.1)
      (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.1) (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.1)
      (fun r hr => hcost hT₂ (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.2 r hr))
      (fun r hr => hcost hT₁ (hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.1 r hr))
      (fun r hr => hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.2 r hr)
      (fun r hr => hABv.mono fun _ h => h.2.2.2.2.2.2.2.2.2.2.1 r hr)
  have hlong : A.card ≤ Anchors.receiverLongRank e := by
    have hB := Finset.card_pos.mpr ⟨0, h0⟩
    rcases he with rfl | rfl
    · change A.card + B.card = 11 at hrank
      change A.card ≤ 10
      omega
    · change A.card + B.card = 14 at hrank
      change A.card ≤ 13
      omega
  have h := Anchors.g22Receiver_checked hP he (by linarith) (by linarith) hat (by linarith)
    (by ring) hs (by linarith) (by linarith) h0 hBA hrank hlong hmiss haper hbranch
  have hbench : Anchors.subquarterBenchmark s ≤ ramp s :=
    max_le (by unfold ramp; linarith) (by unfold ramp; linarith)
  have hmargin : 0 < Anchors.receiverMargin e := by
    rcases he with rfl | rfl <;> norm_num [Anchors.receiverMargin]
  linarith

/-- **Paired cap.** For minimum scales `1/45` to `1/25`, under the guards and an excess,
the window masses at `t` and `(1 + a)/4 - t` are at most `3a/11` together on
`[η, (1 + a)/8]`. -/
theorem windowMass_le_threeEleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 45 ≤ a)
    (ha' : a ≤ 1 / 25) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (htη : quarterBudget a - s ≤ t)
    (htH : t ≤ quarterBudget a / 2)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False)
    (hliteral : ∀ e ∈ ({18, 25, 27} : Finset ℕ), LabelTail U S e 0 (7 / 30) → False)
    (hexcess : ramp s < P s) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (3 / 11) := by
  by_contra! hmass
  have ha₀ : 0 < a := by linarith
  have hb : 0 < quarterBudget a - s := by
    unfold quarterBudget
    linarith
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha₀
  obtain ⟨T₁, T₂, hT₁, hT₂, hT, htrim⟩ := exists_halfWordTrim (m := 2) hP hx (by norm_num)
    (show 0 ≤ t by linarith) (show t ≤ quarterBudget a - t by linarith)
    (by unfold quarterBudget; push_cast; linarith)
  have hR₁ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₁ t hT₁
  have hR₂ := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx T₂ _ hT₂
  have hgap : ∀ᶠ n in U, 0 < ((rowResidues (S n) (x n) (T₁ n)).card : ℝ) / n +
      ((rowResidues (S n) (x n) (T₂ n)).card : ℝ) / n - (x n : ℝ) / n * (3 / 11) :=
    ((hR₁.add hR₂).sub (hx.tendsto.mul tendsto_const_nhds)).eventually
      (lt_mem_nhds (by linarith))
  have hxinf : Tendsto (fun n => (x n : ℝ)) U atTop := by
    refine (hx.tendsto.pos_mul_atTop ha₀ (tendsto_natCast_atTop_atTop.mono_left
      hP.le_atTop)).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    field_simp
  have hcases : ∀ᶠ n in U, (∃ e ∈ lowGuards ∪ {18, 25, 27}, 0 < e ∧ e ∣ x n ∧
      x n / e < (windowFiber (S n) (x n) e (T₁ n) 0).card +
        (windowFiber (S n) (x n) e (T₂ n) 0).card) ∨
      (∃ A B v, ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 39 A B v) ∨
      ∃ A B v, ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 51 A B v := by
    filter_upwards [hgap, htrim, hP.omits, hx.mem, h420, hxinf.eventually_ge_atTop 102,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn htn hno hxn hdn hx102 hn₀
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hstrict : (x n : ℝ) * (3 / 11) < (rowResidues (S n) (x n) (T₁ n)).card +
        (rowResidues (S n) (x n) (T₂ n)).card := by
      rw [← add_div, div_mul_eq_mul_div, sub_pos, div_lt_div_iff_of_pos_right hn'] at hn
      exact hn
    refine threeElevenWindow_cases hxn (by exact_mod_cast hx102)
      (fun z hz hz₀ => Nat.sInf_le ⟨hz₀, hz⟩) hno hdn (hT n) (by omega) ?_
    exact_mod_cast (show (3 : ℝ) * x n < 11 * ((rowResidues (S n) (x n) (T₁ n)).card +
      (rowResidues (S n) (x n) (T₂ n)).card) by linarith)
  rcases Ultrafilter.eventually_or.mp hcases with hE' | hR
  · obtain ⟨e, hE, he⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).mp hE'
    obtain ⟨n, hn⟩ := he.exists
    have hx₀ : ∀ᶠ n in U, 0 < x n := by
      filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha₀)] with n hn
      exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
    have htail := Anchors.labelTail_of_halfFull_windowFibers (α := 0) (β := 0) hP.le_atTop
      (by filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩) hn.1 hx.tendsto hT₁ hT₂
      (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    unfold quarterBudget at htail
    rcases Finset.mem_union.mp hE with hE | hE
    · exact hguard e hE _ (by linarith) htail
    · exact hliteral e hE (labelTail_mono htail (by linarith))
  · rcases Ultrafilter.eventually_or.mp hR with h39 | h51
    · exact receiverWindow_false hP (Or.inl rfl) ha ha' hs hs' htη htH hT₁ hT₂ hexcess h39
    · exact receiverWindow_false hP (Or.inr rfl) ha ha' hs hs' htη htH hT₁ hT₂ hexcess h51

/-- **At a scale.** Under the guards, the profile lies below the ramp. -/
theorem profile_le_paired {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 45 ≤ a)
    (ha' : a ≤ 23 / 625) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False)
    (hliteral : ∀ e ∈ ({18, 25, 27} : Finset ℕ), LabelTail U S e 0 (7 / 30) → False) :
    P s ≤ ramp s := by
  by_contra! hexcess
  have ha₀ : 0 < a := by linarith
  have hfee := standingProfile_fourfoldPhaseFee (s := s) hP ha₀ (by linarith) h420
    (by linarith)
  have hint := integral_le_envelope (θ := 3 / 11) hP ha₀ (ha'.trans (by norm_num)) hs hs'
    (fun t ht => windowMass_le_strip hP h420 ha₀ (ha'.trans (by norm_num)) hs hs'
      (ha₀.le.trans ht.1) ht.2 hguard)
    (fun t ht => windowMass_le_threeEleven hP h420 ha (ha'.trans (by norm_num)) hs hs' ht.1 ht.2
      hguard hliteral hexcess)
  have henv := pairedEnvelope_le_ramp hs ha'
  unfold shortEnvelope at henv
  linarith

/-- Row 19 at minimum scales `1/45` to `23/625`. -/
theorem scaled_paired {s : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) :
    ScaledPrefixBound 420 s (ramp s) (1 / 45) ledgerStart := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hguard (e : ℕ) (he : e ∈ lowGuards) (C : ℝ) (hC : C ≤ 1 / 4)
      (htail : LabelTail U S e 0 C) : False :=
    (not_le.mpr hexcess) (profile_le_ramp_of_tail hP h420 hs hs' he hC htail)
  have hliteral (e : ℕ) (he : e ∈ ({18, 25, 27} : Finset ℕ))
      (htail : LabelTail U S e 0 (7 / 30)) : False := by
    have hceil : Anchors.literalCeiling e = 7 / 30 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      unfold Anchors.literalCeiling Certificates.LiteralConductor.literalCeilingQ
      rcases he with rfl | rfl | rfl <;> norm_num
    have h := Anchors.literalConductor_le_max (s := s) hP h420
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢; omega) (hceil ▸ htail)
    refine (not_le.mpr hexcess) (h.trans (max_le ?_ ?_)) <;>
      · unfold ramp
        linarith
  unfold ledgerStart at ha'
  linarith [profile_le_paired hP h420 ha ha' hs hs' hguard hliteral]

end Erdos361.Row19
