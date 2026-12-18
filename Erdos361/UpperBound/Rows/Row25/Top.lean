module

public import Erdos361.UpperBound.Rows.Row25.Assembly
public import Erdos361.UpperBound.Shared.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.UpperBound.Anchors.A11.Floor
import Erdos361.UpperBound.Anchors.A11.Row25
import Erdos361.UpperBound.Anchors.A11.Widths
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.TopQuotients
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-! # The row-25 top cap

On multiples of `4620`, under strict excess over the row-25 bound, a minimum scale in
`[1/40, 1/10]` leaves at most `a/4` in the last window through the cutoff. Above `a/4` the
fourfold top quotient has a bounded order `e ≥ 64` with frozen labels `D` of density in
`(1/4, 65/256]`. The labels `B t` of `D` reached below the scale `t` carry the prefix mass,
`e P s ≤ ∫_a^s |B t| dt`. The low bound `32|B t| ≤ e` up to `H = 1 + a - 4s`, the density
`65/256` and the pair cap `6/19` on `t + (s - t)` put this integral below the row bound. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace Erdos361.Row25

/-- A threshold indicator integrates to the length above the threshold. -/
private theorem integral_ite_lt {a l s : ℝ} (hal : a ≤ l) (hls : l ≤ s) :
    (∫ t in a..s, if l < t then (1 : ℝ) else 0) = s - l := by
  have hmono : Monotone fun t : ℝ => if l < t then (1 : ℝ) else 0 := fun t t' h => by
    dsimp only
    split_ifs <;> linarith
  have hi {x y : ℝ} : IntervalIntegrable (fun t : ℝ => if l < t then (1 : ℝ) else 0) volume x y :=
    hmono.intervalIntegrable
  have h₁ : (∫ t in a..l, if l < t then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
      rw [uIcc_of_le hal] at ht
      simp [not_lt.mpr ht.2]]
    simp
  have h₂ : (∫ t in l..s, if l < t then (1 : ℝ) else 0) = s - l := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ))
      (Eventually.of_forall fun t ht => by
        rw [uIoc_of_le hls] at ht
        simp [ht.1])]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := l) hi hi, h₁, h₂, zero_add]

/-- **The label integral**. Let the labels of positive mass at order `e` lie in
`A ∋ 0`, and let `B t` hold zero and the labels of `A` of positive mass whose least scale is
below `t`. Each label fills at most the width above its least scale, and label zero at most
`s - a`, so `e P s ≤ ∫_a^s |B t| dt`. -/
private theorem mass_le_integral {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ} {A : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (has : a ≤ s) (h : LabelProfile U S s e μ lam)
    (hA : ∀ r, 0 < μ r → r ∈ A) :
    e * P s ≤ ∫ t in a..s, ((A.filter fun r => r = 0 ∨ (0 < μ r ∧ lam r < t)).card : ℝ) := by
  have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
  let f (r : ZMod e) (t : ℝ) : ℝ := if r = 0 ∨ (0 < μ r ∧ lam r < t) then 1 else 0
  have hf (r : ZMod e) : Monotone (f r) := fun t t' htt' => by
    simp only [f]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (h₁.imp id fun h => ⟨h.1, h.2.trans_le htt'⟩) h₂
    · norm_num
    · exact le_rfl
  have hrow (r : ZMod e) : μ r ≤ ∫ t in a..s, f r t := by
    by_cases h0 : r = 0
    · subst h0
      have hw := labelMass_le_width he hP hs h 0
      rw [max_eq_right (by linarith)] at hw
      simpa [f] using hw
    by_cases hμ : 0 < μ r
    · obtain ⟨hpack, hleast⟩ := labelPacking he hP hs h hμ
      have hfr : f r = fun t => if lam r < t then (1 : ℝ) else 0 := by
        funext t
        simp only [f, h0, hμ, true_and, false_or]
      rw [hfr, integral_ite_lt hleast (by linarith)]
      linarith
    · have hnn : 0 ≤ ∫ t in a..s, f r t := intervalIntegral.integral_nonneg has fun t _ => by
        simp only [f]
        split_ifs <;> norm_num
      linarith [not_lt.mp hμ]
  have hsum : ∑ r : ZMod e, μ r = ∑ r ∈ A, μ r :=
    (Finset.sum_subset (Finset.subset_univ A) fun r _ hr =>
      le_antisymm (not_lt.mp fun h' => hr (hA r h')) (labelMass_nonneg h r)).symm
  have hcard (t : ℝ) : ((A.filter fun r => r = 0 ∨ (0 < μ r ∧ lam r < t)).card : ℝ) =
      ∑ r ∈ A, f r t := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [← sum_labelMass hP.toIsProfile h, hsum]
  calc ∑ r ∈ A, μ r ≤ ∑ r ∈ A, ∫ t in a..s, f r t := Finset.sum_le_sum fun r _ => hrow r
    _ = ∫ t in a..s, ∑ r ∈ A, f r t :=
      (intervalIntegral.integral_finsetSum fun r _ => (hf r).intervalIntegrable).symm
    _ = _ := by simp only [hcard]

/-- **The envelope**. A nondecreasing density at most `L` through `H`, at
most `M` throughout, and with `ρ t + ρ (s - t) ≤ C` on `[H, s/2]`, integrates over `[a, s]` to at
most `(H - a) L + (s - H) M`, and to at most `(H - a) L + (s/2 - H) C + H M` when `H ≤ s/2`. -/
private theorem integral_le_envelope {ρ : ℝ → ℝ} {a H s L M C : ℝ} (hρ : Monotone ρ)
    (haH : a ≤ H) (hH : 0 ≤ H) (hHs : H ≤ s) (hL : ∀ t ≤ H, ρ t ≤ L) (hM : ∀ t, ρ t ≤ M)
    (hC : ∀ t, H ≤ t → t ≤ s / 2 → ρ t + ρ (s - t) ≤ C) :
    (∫ t in a..s, ρ t) ≤ (H - a) * L + (s - H) * M ∧
      (H ≤ s / 2 → (∫ t in a..s, ρ t) ≤ (H - a) * L + (s / 2 - H) * C + H * M) := by
  have hi {x y : ℝ} : IntervalIntegrable ρ volume x y := hρ.intervalIntegrable
  have hci {c x y : ℝ} : IntervalIntegrable (fun _ => c) volume x y := intervalIntegrable_const
  have hlow := intervalIntegral.integral_mono_on haH hi hci fun t ht => hL t ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := H) hi hi]
  refine ⟨?_, fun hHs2 => ?_⟩
  · have hhigh := intervalIntegral.integral_mono_on hHs hi hci fun t _ => hM t
    rw [intervalIntegral.integral_const, smul_eq_mul] at hhigh
    linarith
  · have hρs : Antitone fun t => ρ (s - t) := fun _ _ h => hρ (sub_le_sub_left h _)
    have hreflect : (∫ t in H..(s / 2), ρ (s - t)) = ∫ t in (s / 2)..(s - H), ρ t := by
      rw [intervalIntegral.integral_comp_sub_left (fun t => ρ t), show s - s / 2 = s / 2 by ring]
    have hmid := intervalIntegral.integral_mono_on hHs2 (hi.add hρs.intervalIntegrable) hci
      fun t ht => hC t ht.1 ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add hi hρs.intervalIntegrable, hreflect] at hmid
    have htop := intervalIntegral.integral_mono_on (show s - H ≤ s by linarith) hi hci
      fun t _ => hM t
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at htop
    rw [← intervalIntegral.integral_add_adjacent_intervals (a := H) (b := s / 2) hi hi,
      ← intervalIntegral.integral_add_adjacent_intervals (a := s / 2) (b := s - H) hi hi]
    linarith

/-- **The row-25 top cap**. On multiples of `4620`, with the cutoff in
`[41/180, 47/200]`, the minimum scale in `[1/40, 1/10]` and strict excess over the row bound,
the last window through the cutoff has mass at most `a/4`. -/
theorem windowMass_le_quarter {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n) (hs : 41 / 180 ≤ s)
    (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a) (ha' : a ≤ 1 / 10) (hexcess : bound s < P s) :
    windowMass P a s ≤ a / 4 := by
  classical
  by_contra! hw
  have ha0 : 0 < a := by linarith
  have hs0 : 0 ≤ s := by linarith
  have has : a ≤ s := by linarith
  have hbound : 3 / 13 * s - 1 / 52 < P s := hexcess
  let x (n : ℕ) := leastPositive (S n)
  have hx : IsActualPeriod U S x a := leastPositive_actualPeriod hP ha0
  have hE : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    ((tendsto_nat_floor_mul_div_atTop hs0).comp tendsto_natCast_atTop_atTop).mono_left
      hP.le_atTop
  have hR := Shared.projectedPrefixLimit U S P x a hP.toIsProfile hx (fun n => ⌊s * n⌋₊) s hE
  -- Above `a/4`, the window holds a fixed factor `1 + κ` more than a quarter of the scale.
  let κ := (4 * windowMass P a s - a) / (2 * a)
  have hκ : 0 < κ := div_pos (by linarith) (by linarith)
  have hκa : (1 + κ) * a < 4 * windowMass P a s := by
    have h : κ * (2 * a) = 4 * windowMass P a s - a := div_mul_cancel₀ _ (by linarith)
    linarith
  have hgap : ∀ᶠ n : ℕ in U, (1 + κ) * ((x n : ℝ) / n) <
      4 * (((rowResidues (S n) (x n) ⌊s * n⌋₊).card : ℝ) / n) := by
    have hlim := (hx.tendsto.const_mul (1 + κ)).sub (hR.const_mul 4)
    filter_upwards [hlim.eventually (gt_mem_nhds (show (1 + κ) * a - 4 * windowMass P a s < 0 by
      linarith))] with n hn
    linarith
  have hx₀ : ∀ᶠ n : ℕ in U, 0 < x n := by
    filter_upwards [hx.tendsto.eventually (lt_mem_nhds ha0)] with n hn
    exact Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hbudget : ∀ᶠ n : ℕ in U, 4 * ⌊s * n⌋₊ + 1 ≤ n + x n := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0),
      hx.tendsto.eventually (lt_mem_nhds (show 4 * s - 1 < a by linarith))] with n hn hb
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstrict := (lt_div_iff₀ hn').mp hb
    have hfloor := Nat.floor_le (show 0 ≤ s * n by positivity)
    have h : 4 * ⌊s * n⌋₊ < n + x n := by
      exact_mod_cast (show 4 * (⌊s * n⌋₊ : ℝ) < n + x n by linarith)
    omega
  -- The fourfold top quotient has a bounded order, so it freezes along the ultrafilter.
  have hquot : ∀ᶠ n : ℕ in U, ∃ i : Fin (⌊1 / κ⌋₊ + 1), 0 < (i : ℕ) ∧ (i : ℕ) ∣ x n ∧
      Aperiodic ((rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) +
        (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊)) ∧
      (n : ZMod i) ∉ (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) +
        (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) ∧
      (i : ℕ) < 4 * (rowResidues (S n) i ⌊s * n⌋₊).card ∧
      4 * (rowResidues (S n) i ⌊s * n⌋₊).card ≤ i + 1 ∧
      ∀ z ∈ S n, 4 * ⌊s * n⌋₊ + z + 1 ≤ n + x n → (n : ZMod i) - z ∉
        (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) +
          (rowResidues (S n) i ⌊s * n⌋₊ + rowResidues (S n) i ⌊s * n⌋₊) := by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0), h4620, hP.omits, hx.mem, hx₀, hbudget,
      hgap] with n hn hdn hmiss hxS hx0 hbud hg
    obtain ⟨e, he, hex, haper, hmiss', hcard, hz⟩ := fourfold_quotient hxS hx0 hmiss hbud
    let _ : NeZero e := ⟨he.ne'⟩
    have hrank := fourfold_rank (zero_mem_rowResidues (S n) e ⌊s * n⌋₊)
      (even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 4620).trans hdn)) haper hmiss'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hx' : (0 : ℝ) < x n := Nat.cast_pos.mpr hx0
    have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
    have hg' : (1 + κ) * (x n : ℝ) < 4 * (rowResidues (S n) (x n) ⌊s * n⌋₊).card := by
      have h := mul_lt_mul_of_pos_right hg hn'
      rwa [mul_assoc, mul_assoc, div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hn'.ne'] at h
    have hcard' : ((rowResidues (S n) (x n) ⌊s * n⌋₊).card : ℝ) * e ≤
        (rowResidues (S n) e ⌊s * n⌋₊).card * x n := by exact_mod_cast hcard
    have hrank' : 4 * ((rowResidues (S n) e ⌊s * n⌋₊).card : ℝ) ≤ e + 1 := by
      exact_mod_cast hrank
    have h₁ := mul_lt_mul_of_pos_right hg' he'
    have hκxe : 0 < κ * x n * e := by positivity
    have hlow : (x n : ℝ) * e < x n * (4 * (rowResidues (S n) e ⌊s * n⌋₊).card) := by
      linarith
    have hhigh : (x n : ℝ) * (κ * e) < x n * 1 := by
      linarith [mul_le_mul_of_nonneg_right hrank' hx'.le]
    have hκe : (e : ℝ) < 1 / κ :=
      (lt_div_iff₀ hκ).mpr (by linarith [lt_of_mul_lt_mul_left hhigh hx'.le])
    refine ⟨⟨e, Nat.lt_succ_of_le (Nat.le_floor hκe.le)⟩, he, hex, haper, hmiss', ?_, hrank, hz⟩
    show e < 4 * (rowResidues (S n) e ⌊s * n⌋₊).card
    exact_mod_cast lt_of_mul_lt_mul_left hlow hx'.le
  obtain ⟨i, hi⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp hquot
  generalize (i : ℕ) = c at hi
  obtain ⟨-, hc0, -⟩ := hi.exists
  let _ : NeZero c := ⟨hc0.ne'⟩
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc0
  -- A11 at the frozen order: `c ≥ 64`.
  have h64 : 64 ≤ c := by
    obtain ⟨-, hn⟩ := (A11.fourFull_order_floor_eventually (A11.fourFullWidthBound_row25 hs hs') hP
      h4620 ha has hx (by linarith : a ≤ 4 * a) hbound (e := fun _ => c)
      (hi.mono fun n h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1⟩)).exists
    exact hn
  obtain ⟨A, b, hAb⟩ := A11.exists_frozenLabels U S s c
  obtain ⟨n₀, ⟨⟨-, -, haperA, hmissA, hcA, hrankA, -⟩, hbn₀, hAn₀⟩, hdn₀⟩ :=
    ((hi.and hAb).and h4620).exists
  rw [hAn₀] at haperA hmissA hcA hrankA
  rw [hbn₀] at hmissA
  have hA0 : (0 : ZMod c) ∈ A := hAn₀ ▸ zero_mem_rowResidues (S n₀) c ⌊s * n₀⌋₊
  -- The labels at order `c` and the labels `B t` reached below `t`.
  obtain ⟨μ, lam, hμ⟩ := exists_labelProfile U hs0 c
  have hmemA (r : ZMod c) (hr : 0 < μ r) : r ∈ A := by
    obtain ⟨m, hm, -⟩ := hμ.least r hr
    obtain ⟨n, hmn, -, hAn⟩ := (hm.and hAb).exists
    obtain ⟨-, hmE, hmS, hmr⟩ := mem_labelMembers.mp hmn.1
    rw [← hAn, ← hmr]
    exact natCast_mem_rowResidues hmS hmE
  let B (t : ℝ) : Finset (ZMod c) := A.filter fun r => r = 0 ∨ (0 < μ r ∧ lam r < t)
  have hB0 (t : ℝ) : (0 : ZMod c) ∈ B t := Finset.mem_filter.mpr ⟨hA0, Or.inl rfl⟩
  have hBA (t : ℝ) : (B t).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hBmono {t u : ℝ} (htu : t ≤ u) : B t ⊆ B u := fun r hr => by
    obtain ⟨hrA, h⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrA, h.imp id fun h => ⟨h.1, h.2.trans_le htu⟩⟩
  -- The low bound below `H = 1 + a - 4s`.
  have hlow (t : ℝ) (ht : t ≤ 1 + a - 4 * s) : 32 * (B t).card ≤ c := by
    have hrow (r : ZMod c) (hr : r ∈ B t) : b - r ∉ (A + A) + (A + A) := by
      obtain ⟨-, hr⟩ := Finset.mem_filter.mp hr
      rcases hr with rfl | ⟨hμr, hlr⟩
      · rwa [sub_zero]
      obtain ⟨m, hm, hlim⟩ := hμ.least r hμr
      have hlim' : Tendsto (fun n : ℕ => (4 * (⌊s * n⌋₊ : ℝ) + m n - x n) / n) U
          (𝓝 (4 * s + lam r - a)) :=
        (((hE.const_mul 4).add hlim).sub hx.tendsto).congr fun n => by ring
      obtain ⟨n, ⟨⟨hnb, hmn⟩, ⟨-, -, -, -, -, -, hz⟩, hbn, hAn⟩, hn⟩ :=
        ((((hlim'.eventually (gt_mem_nhds (show 4 * s + lam r - a < 1 by linarith))).and
          hm).and (hi.and hAb)).and (hP.le_atTop (eventually_gt_atTop 0))).exists
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h₁ := (div_lt_one hn').mp hnb
      have h₂ : 4 * ⌊s * n⌋₊ + m n < n + x n := by
        exact_mod_cast (show (4 * ⌊s * n⌋₊ + m n : ℝ) < n + x n by linarith)
      obtain ⟨-, -, hmS, hmr⟩ := mem_labelMembers.mp hmn.1
      have h := hz (m n) hmS (by omega)
      rwa [hbn, hAn, hmr] at h
    have hmissB : b ∉ ((A + A) + (A + A)) + B t := by
      intro h
      obtain ⟨y, hy, r, hr, hyr⟩ := Finset.mem_add.mp h
      apply hrow r hr
      rwa [← hyr, add_sub_cancel_right]
    obtain ⟨d, hd0, hdc, haperd, hmissd, hcardd⟩ := low_quotient hA0 (hB0 t) hmissB hcA
    have hd64 : 64 ≤ d := by
      by_contra! hd63
      let _ : NeZero d := ⟨hd0.ne'⟩
      have hle := A11.fourFull_order_floor (A11.fourFullWidthBound_row25 hs hs') hP h4620 ha has
        (by omega : d ≤ 63) hx (by linarith : a ≤ 4 * a) (hi.mono fun n h => hdc.trans h.2.1)
        (hAb.mono fun n h => ⟨by rw [← ZMod.cast_natCast hdc n, h.1],
          by rw [← image_cast_rowResidues hdc, h.2]⟩) haperd hmissd
      linarith
    have h := Nat.mul_le_mul_left (B t).card hd64
    omega
  -- The pair cap on `t + u ≤ s`.
  have hpair (t u : ℝ) (htu : t ≤ u) (hts : t + u ≤ s) :
      19 * ((B t).card + (B u).card) ≤ 6 * c := by
    have hsub : B t + B u ⊆ A := by
      intro y hy
      obtain ⟨r, hr, r', hr', rfl⟩ := Finset.mem_add.mp hy
      obtain ⟨hrA, hr⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr'A, hr'⟩ := Finset.mem_filter.mp hr'
      rcases hr with rfl | ⟨hμr, hlr⟩
      · rwa [zero_add]
      rcases hr' with rfl | ⟨hμr', hlr'⟩
      · rwa [add_zero]
      obtain ⟨m, hm, hlim⟩ := hμ.least r hμr
      obtain ⟨m', hm', hlim'⟩ := hμ.least r' hμr'
      obtain ⟨n, ⟨⟨⟨hsum, hmn⟩, hmn'⟩, -, hAn⟩, hn⟩ :=
        ((((((hlim.add hlim').eventually (gt_mem_nhds (show lam r + lam r' < s by linarith))).and
          hm).and hm').and hAb).and (hP.le_atTop (eventually_gt_atTop 0))).exists
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h₁ := (div_lt_iff₀ hn').mp (show ((m n : ℝ) + m' n) / n < s by rwa [add_div])
      have hle : m n + m' n ≤ ⌊s * n⌋₊ := Nat.le_floor (by push_cast; linarith)
      obtain ⟨-, -, hmS, hmr⟩ := mem_labelMembers.mp hmn.1
      obtain ⟨-, -, hmS', hmr'⟩ := mem_labelMembers.mp hmn'.1
      have h := natCast_mem_rowResidues (x := c) (add_mem hmS hmS') hle
      rwa [hAn, Nat.cast_add, hmr, hmr'] at h
    exact pair_cap hdn₀ (hB0 t) (hBmono htu) hsub (by rwa [hbn₀]) hcA
  -- The envelope with `L = 1/32`, `M = 65/256` and `C = 6/19`.
  have hint : P s ≤ ∫ t in a..s, ((B t).card : ℝ) / c := by
    have h : (c : ℝ) * P s ≤ ∫ t in a..s, ((B t).card : ℝ) :=
      mass_le_integral hP hs0 has hμ hmemA
    rw [intervalIntegral.integral_div, le_div_iff₀ hc']
    linarith
  have hρ : Monotone fun t => ((B t).card : ℝ) / c := fun t u htu =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (hBmono htu))) hc'.le
  have hL (t : ℝ) (ht : t ≤ 1 + a - 4 * s) : ((B t).card : ℝ) / c ≤ 1 / 32 := by
    have h : (32 : ℝ) * (B t).card ≤ c := by exact_mod_cast hlow t ht
    rw [div_le_iff₀ hc']
    linarith
  have hM (t : ℝ) : ((B t).card : ℝ) / c ≤ 65 / 256 := by
    have h := hBA t
    have h' : (256 : ℝ) * (B t).card ≤ 65 * c := by exact_mod_cast (show 256 * (B t).card ≤
      65 * c by omega)
    rw [div_le_iff₀ hc']
    linarith
  have hC (t : ℝ) (ht : 1 + a - 4 * s ≤ t) (ht' : t ≤ s / 2) :
      ((B t).card : ℝ) / c + ((B (s - t)).card : ℝ) / c ≤ 6 / 19 := by
    have h : (19 : ℝ) * ((B t).card + (B (s - t)).card) ≤ 6 * c := by
      exact_mod_cast hpair t (s - t) (by linarith) (by linarith)
    rw [← add_div, div_le_iff₀ hc']
    linarith
  obtain ⟨h₁, h₂⟩ := integral_le_envelope hρ (by linarith : a ≤ 1 + a - 4 * s)
    (by linarith : 0 ≤ 1 + a - 4 * s) (by linarith : 1 + a - 4 * s ≤ s) hL hM hC
  rcases le_total (s / 2) (1 + a - 4 * s) with hH | hH
  · linarith
  · linarith [h₂ hH]

end Erdos361.Row25
