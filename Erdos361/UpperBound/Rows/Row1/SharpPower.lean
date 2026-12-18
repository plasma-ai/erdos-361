module

public import Erdos361.UpperBound.Rows.Row1.SharpFiberCost
public import Erdos361.Certificates.Row1Middle.SharpPower
import Erdos361.Certificates.T4Generator.Sound
import Erdos361.Certificates.T4Receivers.PairCensusSound
import Erdos361.UpperBound.Rows.Row19.HighRate
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Rows.Row19.Windows
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # High-power windows with the full one-fiber deficit -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row1

open Shared Row19 Certificates Certificates.T4Generator Certificates.Row1Middle
open Certificates.T4Receivers (maskSet)

/-- A label cost persists at any larger bound. -/
private theorem labelCost_mono {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c : ZMod e}
    {κ κ' : ℝ} (h : LabelCost l S e c κ) (hκ : κ ≤ κ') : LabelCost l S e c κ' := by
  obtain ⟨m, hm, hbound⟩ := h
  exact ⟨m, hm, fun ε hε => (hbound ε hε).mono fun n hn =>
    hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩

/-- Two label costs add. -/
private theorem labelCost_add {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ} {c c' : ZMod e}
    {κ κ' : ℝ} (h : LabelCost l S e c κ) (h' : LabelCost l S e c' κ') :
    LabelCost l S e (c + c') (κ + κ') := by
  have hsum := labelCost_sum (r := ![c, c']) (κ := ![κ, κ']) fun i => by
    fin_cases i
    · simpa using h
    · simpa using h'
  simpa [Fin.sum_univ_two] using hsum

/-- A label of the `k`-fold sumset of labels costing at most `κ` costs at most `k κ`. -/
private theorem labelCost_mem_nsmul {l : Filter ℕ} {S : ℕ → AddSubmonoid ℕ} {e : ℕ}
    {A : Finset (ZMod e)} {κ : ℝ} (hA : ∀ α ∈ A, LabelCost l S e α κ) :
    ∀ k : ℕ, ∀ ν ∈ k • A, LabelCost l S e ν (k * κ)
  | 0, ν, hν => by
    rw [zero_nsmul, Finset.mem_zero] at hν
    rw [hν, Nat.cast_zero, zero_mul]
    exact labelCost_zero e
  | k + 1, ν, hν => by
    rw [succ_nsmul] at hν
    obtain ⟨ν', hν', α, hα, rfl⟩ := Finset.mem_add.mp hν
    rw [Nat.cast_succ, add_mul, one_mul]
    exact labelCost_add (labelCost_mem_nsmul hA k ν' hν') (hA α hα)

/-- The least-member bound of a label is at most any nonnegative `L` that each witness
`(m, j)` bounds through `1 - π₂ - (m - 2) π₁ ≤ j L`. -/
private theorem sharpLeast_le {p d e : ℕ} {tp : HighTuple} {L : ℝ} (hL : 0 ≤ L) :
    ∀ {ws : List (ℕ × ℕ)}, (∀ w ∈ ws, 1 ≤ w.2 ∧
      1 - (((highPair p d e tp).val : ℝ) + ((w.1 - 2 : ℕ) : ℝ) * (sharpSingle p d e tp).val) ≤
        w.2 * L) → ((sharpLeast p d e tp ws).val : ℝ) ≤ L
  | [], _ => by simpa [sharpLeast, NQ.val_ofNat] using hL
  | w :: ws, h => by
    rw [show sharpLeast p d e tp (w :: ws) = NQ.max (sharpLeast p d e tp ws)
      (NQ.divNat (NQ.tsub (NQ.ofNat 1)
        (NQ.add (highPair p d e tp) (NQ.nsmul (w.1 - 2) (sharpSingle p d e tp)))) w.2) from rfl]
    rw [NQ.val_max, Rat.cast_max]
    refine max_le (sharpLeast_le hL fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) ?_
    obtain ⟨hj, hw⟩ := h w List.mem_cons_self
    have hj' : (0 : ℝ) < w.2 := by exact_mod_cast hj
    rw [NQ.val_divNat, NQ.val_tsub, NQ.val_ofNat, NQ.val_add, NQ.val_nsmul]
    push_cast
    rw [div_le_iff₀ hj']
    exact max_le (by linarith) (by positivity)

/-- A list of nonnegative rationals added by `foldr` has the sum of their values. -/
private theorem val_foldr_add (f : ℕ → NQ) : ∀ l : List ℕ,
    (((l.foldr (fun r acc => NQ.add (f r) acc) (NQ.ofNat 0)).val : ℚ) : ℝ) =
      (l.map fun r => ((f r).val : ℝ)).sum
  | [] => by simp [NQ.val_ofNat]
  | r :: l => by
    rw [List.foldr_cons, NQ.val_add, Rat.cast_add, val_foldr_add f l, List.map_cons,
      List.sum_cons]

/-- A sum over `List.range` is the sum over `Finset.range`. -/
private theorem sum_list_range (g : ℕ → ℝ) : ∀ e : ℕ,
    ((List.range e).map g).sum = ∑ i ∈ Finset.range e, g i
  | 0 => by simp
  | e + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
      sum_list_range g e]
    simp

/-- A sum over the residues modulo `e` of a function of their values is the sum over
`range e`. -/
private theorem sum_zmod_val {e : ℕ} [NeZero e] (g : ℕ → ℝ) :
    ∑ r : ZMod e, g r.val = ∑ i ∈ Finset.range e, g i := by
  refine Finset.sum_nbij (fun r => r.val) (fun r _ => Finset.mem_range.mpr (ZMod.val_lt r))
    (fun r _ r' _ h => ZMod.val_injective e h) (fun i hi => ?_) (fun _ _ => rfl)
  refine ⟨(i : ZMod e), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hi))]

/-! ### The high-rate window -/

/-- **High-rate window.** Let `h` copies of the window of length `Y = w a` at `t` fit
the budget `h t ≤ 1 + Y`, and let a tuple passing `sharpTupleOK` have a top at least `t`, a
length at most `Y` and a benchmark below the profile at its cutoff. If the orders pass
`highOrdersOK`, the window holds at most `p/d` of its length. -/
theorem windowMass_le_sharpPower {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    {h p d w : ℕ} {cases : List (ℕ × ℕ × List HighSupport)}
    (hcases : highOrdersOK h p d cases = true) (hd : 0 < d) {tp : HighTuple}
    (htp : sharpTupleOK p d cases tp = true) (hw : 0 < w) {t : ℝ} (ht : 0 ≤ t)
    (hbudget : (h : ℝ) * t ≤ 1 + w * a) (htop : t ≤ tp.top.val)
    (hscale : (tp.scale.val : ℝ) ≤ w * a) (hB : (tp.bench.val : ℝ) < P tp.cutoff.val) :
    windowMass P (w * a) t ≤ w * a * (p / d) := by
  classical
  have h3 : 3 ≤ h := by
    simp only [highOrdersOK, Bool.and_eq_true, Nat.ble_eq] at hcases
    exact hcases.1.1
  set Y : ℝ := w * a with hYdef
  have hY : 0 < Y := by positivity
  -- The period `w x` of scale `Y`.
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ, IsActualPeriod U S y Y := by
    have hx := leastPositive_actualPeriod hP ha
    refine ⟨fun n => w * leastPositive (S n), hx.mem.mono fun n hn => ?_, ?_, hY⟩
    · simpa only [smul_eq_mul] using (S n).nsmul_mem hn w
    · simpa only [Nat.cast_mul, mul_div_assoc] using
        (tendsto_const_nhds (x := (w : ℝ))).mul hx.tendsto
  have hy₀ : ∀ᶠ n in U, 0 < y n := by
    filter_upwards [hy.tendsto.eventually (lt_mem_nhds hY)] with n hn
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [h0] at hn
  -- Trim the `h` cutoffs to integers with the exact budget.
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    Shared.tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  obtain ⟨Tf, -, hlim, htrim, hmono, hmass⟩ := Shared.inwardTrim U S P y Y (fun n => n) 1 h
    (fun _ => t) hP.toIsProfile hy hone (by linarith) (fun _ => ht) (by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using hbudget)
  let i₀ : Fin h := ⟨0, by omega⟩
  set T := Tf i₀ with hTdef
  have hTeq (i : Fin h) (n : ℕ) : Tf i n = T n :=
    le_antisymm (hmono i i₀ le_rfl n) (hmono i₀ i le_rfl n)
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) := hlim i₀
  have hbud : ∀ᶠ n in U, h * T n + 1 ≤ n + y n := by
    filter_upwards [htrim] with n hn
    simpa only [hTeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      using hn
  have hR : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y t)) := hmass i₀
  by_contra! hW
  -- Eventually the window holds more than `p/d` of the period, so it is saturated.
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hgap : 0 < d * windowMass P Y t - p * Y := by
    have h1 := mul_lt_mul_of_pos_left hW hd'
    have h2 : (d : ℝ) * (Y * (p / d)) = p * Y := by field_simp
    linarith
  have hlimgap : Tendsto (fun n => (d : ℝ) * (((rowResidues (S n) (y n) (T n)).card : ℝ) / n) -
      p * ((y n : ℝ) / n)) U (𝓝 (d * windowMass P Y t - p * Y)) :=
    (hR.const_mul _).sub (hy.tendsto.const_mul _)
  have hsat : ∀ᶠ n in U, ∃ e ≤ highOrderBound h p d,
      HighSaturated cases (S n) n (y n) (T n) h p d e := by
    filter_upwards [hlimgap.eventually (lt_mem_nhds hgap), hP.le_atTop (eventually_gt_atTop 0),
      hy.mem, hy₀, hP.omits, h420, hbud] with n hgn hn₀ hyS hy0 hmiss hdiv hbn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have h1 := mul_pos hgn hn'
    have e1 : ((d : ℝ) * (((rowResidues (S n) (y n) (T n)).card : ℝ) / n) -
        p * ((y n : ℝ) / n)) * n = d * (rowResidues (S n) (y n) (T n)).card - p * y n := by
      field_simp
    rw [e1] at h1
    have hRn : p * y n < d * (rowResidues (S n) (y n) (T n)).card := by
      exact_mod_cast (show ((p * y n : ℕ) : ℝ) <
        ((d * (rowResidues (S n) (y n) (T n)).card : ℕ) : ℝ) by push_cast; linarith)
    exact highRate_saturated hcases hd hyS hy0 hmiss hdiv hbn hRn
  -- Fix the order, the top labels and the target label.
  obtain ⟨e, -, hsatE⟩ := exists_eventually_of_bounded hsat
  obtain ⟨n₁, hn₁⟩ := hsatE.exists
  have he : 0 < e := hn₁.pos
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨A, hA⟩ := exists_eventually_eq U fun n => topLabels (S n) (y n) (T n) e
  obtain ⟨β, hβ⟩ := eventually_targetLabel U e
  obtain ⟨n₀, hsat₀, hA₀, hβ₀⟩ := (hsatE.and (hA.and hβ)).exists
  have hnb : n₀ % e = β.val := by rw [← hβ₀, ZMod.val_natCast]
  obtain ⟨s, hs, hwit, hsA⟩ := hsat₀.listed
  rw [hnb] at hs hwit
  have hsA' : maskSet e s.mask = A := hA₀ ▸ hsA
  have hsmall := hsat₀.small
  simp only [highSupports, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    beq_iff_eq] at hs
  obtain ⟨c, ⟨hc, hce, -⟩, hsc⟩ := hs
  have hwidth : ((sharpWidth p d e s tp).val : ℝ) ≤ e * tp.bench.val := by
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp htp c hc) s hsc
    rw [hce] at h1
    have h2 := cast_le h1
    rw [NQ.val_nsmul] at h2
    push_cast at h2
    exact h2
  -- Pair tails from the holes, and single costs from the half-full fibers.
  set δ := highSize p d e * d - p * e with hδdef
  have htail : ∀ α ∈ A, ∀ α' ∈ A,
      LabelTail U S e (α + α') (t + t - (2 - ((2 * δ : ℕ) : ℝ) / d) * Y) := by
    intro α hα α' hα'
    refine labelTail_of_filled_windowHoles (p := 2 * δ) (q := d) hP.le_atTop
      (hy₀.and hy.mem) he (by omega) hy.tendsto hT hT ?_
    filter_upwards [hsatE, hA] with n hn hAn
    exact ⟨hn.dvd, hn.holes α (hAn ▸ hα) α' (hAn ▸ hα')⟩
  let coef : ℝ := 1 - (δ : ℝ) / d
  have hcost : ∀ α ∈ A, LabelCost U S e α (t - coef * Y) := by
    intro α hα
    refine labelCost_of_sharp_windowHoles hP.le_atTop he hd hy.tendsto hT ?_
    filter_upwards [hsatE, hA] with n hn hAn
    have hα' := hAn ▸ hα
    refine ⟨hn.dvd, hn.half α hα', ?_⟩
    have hp := hn.holes α hα' α hα'
    change d * (_ + _) ≤ 2 * δ * _ at hp
    rw [← two_mul, Nat.mul_left_comm d 2, Nat.mul_assoc] at hp
    omega
  set π₂ : ℝ := max (t + t - (2 - ((2 * δ : ℕ) : ℝ) / d) * Y) 0 with hπ₂def
  set π₁ : ℝ := max (t - coef * Y) 0 with hπ₁def
  have hcoef : ((⟨2 * d - 2 * δ, d - 1⟩ : NQ).val : ℝ) = 2 - ((2 * δ : ℕ) : ℝ) / d := by
    simp only [NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    push_cast [show 2 * δ ≤ 2 * d by omega]
    field_simp
  have hcoef0 : (0 : ℝ) ≤ 2 - ((2 * δ : ℕ) : ℝ) / d := by
    rw [← hcoef]
    exact_mod_cast NQ.val_nonneg _
  have hπ₂ : π₂ ≤ (highPair p d e tp).val := by
    have key := mul_le_mul_of_nonneg_left hscale hcoef0
    rw [highPair, NQ.val_tsub, Rat.cast_max, NQ.val_nsmul, NQ.val_mul, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_mul, hcoef]
    push_cast at key ⊢
    refine max_le_max ?_ le_rfl
    push_cast
    linarith
  have hcoef₁ : ((⟨d - δ, d - 1⟩ : NQ).val : ℝ) = coef := by
    simp only [coef, NQ.val, NQ.den, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    push_cast [show δ ≤ d by omega]
    field_simp
  have hcoef₁₀ : 0 ≤ coef := by
    rw [← hcoef₁]
    exact_mod_cast NQ.val_nonneg _
  have hπ₁ : π₁ ≤ (sharpSingle p d e tp).val := by
    rw [sharpSingle, NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
      NQ.val_mul, Rat.cast_mul, hcoef₁, hπ₁def]
    exact max_le_max (by linarith [mul_le_mul_of_nonneg_left hscale hcoef₁₀]) le_rfl
  -- The label profile at the run's cutoff.
  set C : ℝ := (tp.cutoff.val : ℝ) with hCdef
  have hC : 0 ≤ C := by rw [hCdef]; exact_mod_cast NQ.val_nonneg _
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile (S := S) U hC e
  have hlam : ∀ r : ZMod e, 0 < μ r →
      ((sharpLeast p d e tp (s.wit.getD r.val [])).val : ℝ) ≤ lam r := by
    intro r hr
    have hpack := labelPacking he hP hC hL hr
    refine sharpLeast_le (ha.le.trans hpack.2) fun w hw => ?_
    have hwr := List.all_eq_true.mp (List.all_eq_true.mp hwit r.val
      (List.mem_range.mpr (ZMod.val_lt r))) w hw
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hwr
    obtain ⟨⟨⟨h2m, -⟩, hj⟩, hbit⟩ := hwr
    refine ⟨hj, ?_⟩
    -- The label `b - j r` lies in the `m`-fold sumset of `A`.
    have hmem : β - w.2 • r ∈ w.1 • A := by
      have h1 := (testBit_iff_mem (Nat.mod_lt _ he)).mp hbit
      rw [maskSet_maskNsmul, hsA'] at h1
      convert h1 using 1
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (ZMod.val_lt r).le,
        ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, nsmul_eq_mul]
      ring
    obtain ⟨m', hm'⟩ : ∃ m', w.1 = m' + 2 := ⟨w.1 - 2, by omega⟩
    rw [hm', add_nsmul, two_nsmul] at hmem
    obtain ⟨ν', hν', ρ, hρ, hsum⟩ := Finset.mem_add.mp hmem
    obtain ⟨α, hα, α', hα', rfl⟩ := Finset.mem_add.mp hρ
    have hc' := labelCost_mem_nsmul (fun γ hγ => labelCost_mono (hcost γ hγ)
      (le_max_left _ _ : t - coef * Y ≤ π₁)) m' ν' hν'
    have ht2 := labelTail_mono (htail α hα α' hα') (le_max_left _ _ : _ ≤ π₂)
    have htt := labelTail_add_labelCost (le_max_right _ _ : 0 ≤ π₂) ht2 hc'
    rw [show α + α' + ν' = β - w.2 • r by rw [← hsum]; abel] at htt
    have hlr := labelLeastRow hP hL hβ hr
      (add_nonneg (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))) htt
    rw [hm', Nat.add_sub_cancel]
    have hm0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
    nlinarith
  -- The label masses: `e P(C) ≤ ∑ (C - L_r)₊ = sharpWidth ≤ e B`.
  have hmassC : (e : ℝ) * P C ≤ e * tp.bench.val := by
    rw [← sum_labelMass hP.toIsProfile hL]
    calc ∑ r : ZMod e, μ r
        ≤ ∑ r : ZMod e, ((NQ.tsub tp.cutoff
            (sharpLeast p d e tp (s.wit.getD r.val []))).val : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [NQ.val_tsub, Rat.cast_max, Rat.cast_sub, Rat.cast_zero]
          by_cases hr : 0 < μ r
          · exact le_max_of_le_left (by linarith [(labelPacking he hP hC hL hr).1, hlam r hr])
          · exact le_max_of_le_right (le_of_not_gt hr)
      _ = ((sharpWidth p d e s tp).val : ℝ) := by
          rw [sum_zmod_val (fun i => ((NQ.tsub tp.cutoff
            (sharpLeast p d e tp (s.wit.getD i []))).val : ℝ)), sharpWidth, val_foldr_add,
            sum_list_range]
      _ ≤ e * tp.bench.val := hwidth
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have := le_of_mul_le_mul_left hmassC he'
  linarith

end Erdos361.Row1
