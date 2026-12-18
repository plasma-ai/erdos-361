module

public import Erdos361.UpperBound.Rows.Row25.Assembly
public import Erdos361.UpperBound.Rows.Row19.ReceiverWindows
public import Erdos361.UpperBound.Rows.Row19.SmallEnvelope
public import Erdos361.UpperBound.Rows.Row19.Windows
import Erdos361.UpperBound.Anchors.HalfFullTail
import Erdos361.UpperBound.Anchors.ReceiverComplete
import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Paired caps with receivers for row 25

On the two highest scale bands of `G22` the paired cap `θ` is exceeded at the receiver orders
39 and 51 by less than the receiver deficit. As in row 19's `3/11` cap
(`Row19.windowMass_le_threeEleven`), two windows above the cap then leave less than one fiber
of holes at an order of `E`, at most `p e / q e` fibers at an order of `F`, or the A14
receiver data at order 39 or 51. The receiver margins `2477/780000` and `2244797/459459000`
exceed the gap `1/550` between the subquarter benchmark and the row bound, so an excess over
the row bound excludes the receivers. -/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise

namespace Erdos361.Row25

open Row19 (HalfWordPair quarterBudget)

/-- **A14 on an excess.** Receiver data at order 39 or 51 for eventually every target, at the
trims of `t` and `(1 + a)/4 - t`, exclude an excess over the row bound. -/
theorem receiverWindow_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} {e : ℕ} {T₁ T₂ : ℕ → ℕ} (hP : StandingProfile U S P a) (he : e = 39 ∨ e = 51)
    (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 40) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2)
    (hT₁ : Tendsto (fun n => (T₁ n : ℝ) / n) U (𝓝 t))
    (hT₂ : Tendsto (fun n => (T₂ n : ℝ) / n) U (𝓝 (quarterBudget a - t)))
    (hexcess : bound s < P s)
    (hwin : ∀ᶠ n in U, ∃ A B v,
      Row19.ReceiverWindow (S n) n (leastPositive (S n)) (T₁ n) (T₂ n) e A B v) : False := by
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
    (P := fun p n => Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e p.1 p.2.1 p.2.2)).mp
    (hwin.mono fun n ⟨A, B, v, h⟩ => ⟨(A, B, v), h⟩)
  change ∀ᶠ n in U, Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) e A B v at hABv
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
    obtain ⟨m, hm, hmw⟩ := labelCost_of_halfFullWindow (S := S) hP.le_atTop he₀ hx.tendsto hT
      (c := c) (by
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
  have h := Anchors.g22Receiver_checked (s := s) hP he ha (by linarith) hat (by linarith)
    (by ring) (by linarith) (by linarith) (by linarith) h0 hBA hrank hlong hmiss haper hbranch
  have hmargin : 1 / 550 ≤ Anchors.receiverMargin e := by
    rcases he with rfl | rfl <;> norm_num [Anchors.receiverMargin]
  have hbench : Anchors.subquarterBenchmark s ≤ bound s + 1 / 550 :=
    max_le (by unfold bound; linarith) (by unfold bound; linarith)
  linarith

/-- The cases of an allowed pair under the paired cap `θ`: it fits the cap, leaves less than
one fiber of holes at an order of `E`, at most `p e / q e` fibers at an order of `F`, or has the
receiver rank at order 39 or 51 within the receiver deficit. -/
def ReceiverCases (θ : ℝ) (E F : Finset ℕ) (p q : ℕ → ℕ) : Prop :=
  ∀ e k : ℕ, HalfWordPair e 2 4620 k →
    (k : ℝ) ≤ θ * e ∨ ((k : ℝ) - 1 ≤ θ * e ∧ e ∈ E) ∨ (e ∈ F ∧ q e * ((k : ℝ) - θ * e) ≤ p e) ∨
      ((e = 39 ∨ e = 51) ∧ k = Anchors.receiverRank e ∧
        11 * ((k : ℝ) - θ * e) ≤ Anchors.receiverDeficitNumerator e)

/-- **Dichotomy with receivers for one target.** Two windows whose rows together exceed `θ` of
the period leave more than one fiber of zero-label members at an order of `E`, at most
`p e / q e` fibers of zero-label holes at an order of `F`, or give receiver data at order 39 or
51. -/
theorem receiverWindow_cases {S : AddSubmonoid ℕ} {n x T₁ T₂ : ℕ} {θ : ℝ} {E F : Finset ℕ}
    {p q : ℕ → ℕ} (hxS : x ∈ S) (hx : 102 ≤ x) (hmin : ∀ z ∈ S, 0 < z → x ≤ z) (hn : n ∉ S)
    (h4620 : 4620 ∣ n) (hT : T₁ ≤ T₂) (hbudget : 4 * (T₁ + T₂) + 1 ≤ n + x)
    (hmass : (x : ℝ) * θ < (rowResidues S x T₁).card + (rowResidues S x T₂).card)
    (hcases : ReceiverCases θ E F p q) :
    (∃ e ∈ E, 0 < e ∧ e ∣ x ∧
      x / e < (windowFiber S x e T₁ 0).card + (windowFiber S x e T₂ 0).card) ∨
    (∃ e ∈ F, 0 < e ∧ e ∣ x ∧
      q e * (windowHoles S x e T₁ 0 + windowHoles S x e T₂ 0) ≤ p e * (x / e)) ∨
    (∃ A B v, Row19.ReceiverWindow S n x T₁ T₂ 39 A B v) ∨
    ∃ A B v, Row19.ReceiverWindow S n x T₁ T₂ 51 A B v := by
  classical
  obtain ⟨e, he, hex, hen, h0, hsub, hmiss, haper, hlow, hup, -, -⟩ :=
    Row19.halfWordWindowCap_aperiodic (m := 2) hxS (by omega) hn (by norm_num) hT (by omega)
  have hholes (T : ℕ) : ∑ α ∈ (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e),
      windowHoles S x e T α + (rowResidues S x T).card =
        ((rowResidues S x T).image (ZMod.cast : ZMod x → ZMod e)).card * (x / e) := by
    rw [← Shared.sum_card_windowFiber hxS (by omega) hex, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun α _ => by
        unfold windowHoles
        exact Nat.sub_add_cancel (Shared.card_windowFiber_le_div he hex T α),
      Finset.sum_const, smul_eq_mul]
  have h₁ := hholes T₁
  have h₂ := hholes T₂
  set U' := (rowResidues S x T₁).image (ZMod.cast : ZMod x → ZMod e)
  set V' := (rowResidues S x T₂).image (ZMod.cast : ZMod x → ZMod e)
  have hpair : HalfWordPair e 2 4620 (U'.card + V'.card) :=
    ⟨n, h4620, hen, U', V', h0, hsub, hmiss, hlow, hup, rfl⟩
  set H := ∑ α ∈ U', windowHoles S x e T₁ α + ∑ α ∈ V', windowHoles S x e T₂ α
  have hHk : H + ((rowResidues S x T₁).card + (rowResidues S x T₂).card) =
      (U'.card + V'.card) * (x / e) := by
    rw [Nat.add_mul]
    omega
  have hxR : ((x / e : ℕ) : ℝ) * e = x := by exact_mod_cast Nat.div_mul_cancel hex
  have hq₀ : (0 : ℝ) ≤ (x / e : ℕ) := Nat.cast_nonneg _
  have hHlt : (H : ℝ) < (((U'.card + V'.card : ℕ) : ℝ) - θ * e) * (x / e : ℕ) := by
    have hHkR : (H : ℝ) + ((rowResidues S x T₁).card + (rowResidues S x T₂).card) =
        ((U'.card + V'.card : ℕ) : ℝ) * (x / e : ℕ) := by exact_mod_cast hHk
    have hθ : θ * e * (x / e : ℕ) = x * θ := by
      rw [← hxR]
      ring
    rw [sub_mul, hθ]
    linarith
  have hz₁ : windowHoles S x e T₁ 0 ≤ ∑ α ∈ U', windowHoles S x e T₁ α :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  have hz₂ : windowHoles S x e T₂ 0 ≤ ∑ α ∈ V', windowHoles S x e T₂ α :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hsub h0)
  rcases hcases e _ hpair with hk | ⟨hk, hE⟩ | ⟨hF, hk⟩ | ⟨hR, hk, hkR⟩
  · exfalso
    have := mul_le_mul_of_nonneg_right (sub_nonpos.mpr hk) hq₀
    have : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    linarith
  · refine Or.inl ⟨e, hE, he, hex, ?_⟩
    have hlt : (H : ℝ) < (x / e : ℕ) := by
      have := mul_le_mul_of_nonneg_right (show ((U'.card + V'.card : ℕ) : ℝ) - θ * e ≤ 1 by
        linarith) hq₀
      linarith
    have hlt' : H < x / e := by exact_mod_cast hlt
    have hf₁ := Shared.card_windowFiber_le_div (S := S) he hex T₁ 0
    have hf₂ := Shared.card_windowFiber_le_div (S := S) he hex T₂ 0
    have hw₁ : windowHoles S x e T₁ 0 + (windowFiber S x e T₁ 0).card = x / e := by
      unfold windowHoles
      exact Nat.sub_add_cancel hf₁
    have hw₂ : windowHoles S x e T₂ 0 + (windowFiber S x e T₂ 0).card = x / e := by
      unfold windowHoles
      exact Nat.sub_add_cancel hf₂
    omega
  · refine Or.inr (Or.inl ⟨e, hF, he, hex, ?_⟩)
    have hle : (q e : ℝ) * H ≤ p e * (x / e : ℕ) := by
      calc (q e : ℝ) * H
          ≤ q e * ((((U'.card + V'.card : ℕ) : ℝ) - θ * e) * (x / e : ℕ)) :=
            mul_le_mul_of_nonneg_left hHlt.le (Nat.cast_nonneg _)
        _ = q e * (((U'.card + V'.card : ℕ) : ℝ) - θ * e) * (x / e : ℕ) := by ring
        _ ≤ p e * (x / e : ℕ) := mul_le_mul_of_nonneg_right hk hq₀
    have hle' : q e * H ≤ p e * (x / e) := by exact_mod_cast hle
    exact (Nat.mul_le_mul_left _ (by omega)).trans hle'
  · right
    right
    have hnum : 11 * H < Anchors.receiverDeficitNumerator e * (x / e) := by
      have hlt : (11 : ℝ) * H < Anchors.receiverDeficitNumerator e * (x / e : ℕ) := by
        have := mul_le_mul_of_nonneg_right hkR hq₀
        nlinarith
      exact_mod_cast hlt
    have hU (z : ℕ) (hz : z ∈ S) (hzT : z ≤ T₁) : (z : ZMod e) ∈ U' :=
      Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hz hzT,
        ZMod.cast_natCast hex z⟩
    have hV (z : ℕ) (hz : z ∈ S) (hzT : z ≤ T₂) : (z : ZMod e) ∈ V' :=
      Finset.mem_image.mpr ⟨(z : ZMod x), natCast_mem_rowResidues hz hzT,
        ZMod.cast_natCast hex z⟩
    have hX : ((∑ _ : Fin 2, U') + ∑ _ : Fin 2, V') + ((∑ _ : Fin 2, U') + ∑ _ : Fin 2, V') =
        4 • U' + 4 • V' := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      abel
    rw [hX] at hmiss haper
    have h420 : 420 ∣ n := (by norm_num : 420 ∣ 4620).trans h4620
    rcases hR with rfl | rfl
    · exact Or.inl (Row19.receiverWindow_of_supports (Or.inl rfl) hex (by omega) hmin h420 hen h0
        hsub hmiss haper hk hU hV hnum)
    · exact Or.inr (Row19.receiverWindow_of_supports (Or.inr rfl) hex (by omega) hmin h420 hen
        h0 hsub hmiss haper hk hU hV hnum)

/-- **Paired cap with receivers.** On minimum scales `1/50` to `1/40`, under an excess over the
row bound, the window masses at `t` and `(1 + a)/4 - t` are at most `θ a` together on
`[η, (1 + a)/8]` when no order of `E` has a whole-phase zero-label tail and no order of `F` a
filled one. -/
theorem windowMass_pair_le_of_receivers {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t θ : ℝ} {E F : Finset ℕ} {p q : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha : 1 / 50 ≤ a) (ha' : a ≤ 1 / 40) (hs : 41 / 180 ≤ s)
    (hs' : s ≤ 47 / 200) (htη : quarterBudget a - s ≤ t) (htH : t ≤ quarterBudget a / 2)
    (hpq : ∀ e ∈ F, 2 * p e < q e) (hcases : ReceiverCases θ E F p q)
    (hguard : ∀ e ∈ E, LabelTail U S e 0 (quarterBudget a - a) → False)
    (hfilled : ∀ e ∈ F, LabelTail U S e 0 (quarterBudget a - (2 - p e / q e) * a) → False)
    (hexcess : bound s < P s) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * θ := by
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
      ((rowResidues (S n) (x n) (T₂ n)).card : ℝ) / n - (x n : ℝ) / n * θ :=
    ((hR₁.add hR₂).sub (hx.tendsto.mul tendsto_const_nhds)).eventually
      (lt_mem_nhds (by linarith))
  have hxinf : Tendsto (fun n => (x n : ℝ)) U atTop := by
    refine (hx.tendsto.pos_mul_atTop ha₀ (tendsto_natCast_atTop_atTop.mono_left
      hP.le_atTop)).congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    field_simp
  have hx₀ : ∀ᶠ n in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha₀)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hcases' : ∀ᶠ n in U, (∃ e ∈ E, 0 < e ∧ e ∣ x n ∧
      x n / e < (windowFiber (S n) (x n) e (T₁ n) 0).card +
        (windowFiber (S n) (x n) e (T₂ n) 0).card) ∨
      (∃ e ∈ F, 0 < e ∧ e ∣ x n ∧ q e * (windowHoles (S n) (x n) e (T₁ n) 0 +
        windowHoles (S n) (x n) e (T₂ n) 0) ≤ p e * (x n / e)) ∨
      (∃ A B v, Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 39 A B v) ∨
      ∃ A B v, Row19.ReceiverWindow (S n) n (x n) (T₁ n) (T₂ n) 51 A B v := by
    filter_upwards [hgap, htrim, hP.omits, hx.mem, h4620, hxinf.eventually_ge_atTop 102,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn htn hno hxn hdn hx102 hn₀
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hstrict : (x n : ℝ) * θ < (rowResidues (S n) (x n) (T₁ n)).card +
        (rowResidues (S n) (x n) (T₂ n)).card := by
      rw [← add_div, div_mul_eq_mul_div, sub_pos, div_lt_div_iff_of_pos_right hn'] at hn
      exact hn
    exact receiverWindow_cases hxn (by exact_mod_cast hx102)
      (fun z hz hz₀ => Nat.sInf_le ⟨hz₀, hz⟩) hno hdn (hT n) (by omega) hstrict hcases
  have hxS : ∀ᶠ n in U, 0 < x n ∧ x n ∈ S n := by
    filter_upwards [hx₀, hx.mem] with n h₀ h₁ using ⟨h₀, h₁⟩
  rcases Ultrafilter.eventually_or.mp hcases' with hE' | hrest
  · obtain ⟨e, hE, he⟩ := (Ultrafilter.eventually_exists_mem_iff E.finite_toSet).mp hE'
    obtain ⟨n, hn⟩ := he.exists
    have htail := Anchors.labelTail_of_halfFull_windowFibers (α := 0) (β := 0) hP.le_atTop hxS
      hn.1 hx.tendsto hT₁ hT₂ (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hguard e hE (Row19.labelTail_mono htail (by ring_nf; rfl))
  rcases Ultrafilter.eventually_or.mp hrest with hF' | hR
  · obtain ⟨e, hF, he⟩ := (Ultrafilter.eventually_exists_mem_iff F.finite_toSet).mp hF'
    obtain ⟨n, hn⟩ := he.exists
    have htail := Row19.labelTail_of_filled_windowHoles (α := 0) (β := 0) hP.le_atTop hxS hn.1
      (hpq e hF) hx.tendsto hT₁ hT₂ (by filter_upwards [he] with n hn using hn.2)
    rw [add_zero] at htail
    exact hfilled e hF (Row19.labelTail_mono htail (by ring_nf; rfl))
  rcases Ultrafilter.eventually_or.mp hR with h39 | h51
  · exact receiverWindow_false hP (Or.inl rfl) ha ha' hs hs' htη htH hT₁ hT₂ hexcess h39
  · exact receiverWindow_false hP (Or.inr rfl) ha ha' hs hs' htη htH hT₁ hT₂ hexcess h51

end Erdos361.Row25
