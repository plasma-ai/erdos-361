module

public import Erdos361.Certificates.T7Z2.Sound
public import Erdos361.UpperBound.Anchors.A2.Cover
public import Erdos361.UpperBound.Rows.T7.Shadow
import Erdos361.Certificates.T7Z2.Pieces
import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T7.Cap420
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Case B of Z2

On multiples of `420`, at a least scale `a` in `[4/45, 4267/48000]` or
`[12803/144000, 179/2000]`, let the bottom donor below `c = 23/60 - 3a` have mass
`p = P(c) > π(a) = -217/1000 + 5a/2`. Then `P(23/60) ≤ 1/12`. Since `4a < 23/60 ≤ 5a`,
`P(23/60) = p + X_0 + X_1 + X_2` with `X_i = Z_a(23/60 - i a)`, and the certificate `T7Z2`
(`Certificates.T7Z2.Piece.sound`) bounds that sum from the facts of its rows, which hold here
under `P(23/60) > 1/12`:

- the donor has a Lev type `(d, κ)` with `d κ p ≤ w ≤ d (κ + 1) p`, span `w ≤ c - a` and
  residue `ρ` (`T7.exists_shadowDonor`), and no compatible block straddles the target;
- a budgeted triple of the cutoffs `23/60 - i a` carries at most `a` (`unsaturatedTriple`): a
  saturated one makes every member below `c n` a multiple of its order `e ≥ 8`, so `8 p ≤ c - a`,
  which is below `8 π(a)` for `a ≥ 4/45`;
- the pair caps (`T7.cap420`);
- the shadow lemma for the class masses `Q_q(t)` of the members of each class `q` modulo `d`
  (`classFacts`): one member per `d` of length, none where a reflected filled block lies, and at
  most the Lev deficit where a reflected donor sumset lies. -/

@[expose] public section

open Filter Topology

namespace Erdos361.A2

open Shared Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-! ## Class masses -/

/-- Two floors differ by at most the difference of their arguments plus one. -/
theorem floor_sub_floor_le {x y : ℝ} (hxy : x ≤ y) : (⌊y⌋₊ : ℝ) - ⌊x⌋₊ ≤ y - x + 1 := by
  have hx := Nat.lt_floor_add_one x
  rcases le_or_gt 0 y with hy | hy
  · have := Nat.floor_le hy
    linarith
  · rw [Nat.floor_of_nonpos hy.le, Nat.floor_of_nonpos (by linarith)]
    simp only [Nat.cast_zero]
    linarith

/-- **One member per `d` of length.** The members of a class modulo `d` through `t n` have a
mass `Q(t)` with `d (Q(u) - Q(l)) ≤ u - l` for `l ≤ u`. -/
theorem classMass_len {d : ℕ} (hd : 0 < d) {q : ZMod d} {Q : ℝ → ℝ}
    (hQ : ∀ t : ℝ, Tendsto (fun n => ((labelMembers (S n) ⌊t * n⌋₊ d q).card : ℝ) / n) U
      (𝓝 (Q t)))
    (hl : (U : Filter ℕ) ≤ atTop) (l u : ℝ) (hlu : l ≤ u) : d * (Q u - Q l) ≤ u - l := by
  classical
  have hlim : Tendsto (fun n : ℕ => (d : ℝ) * (((labelMembers (S n) ⌊u * n⌋₊ d q).card : ℝ) / n -
      ((labelMembers (S n) ⌊l * n⌋₊ d q).card : ℝ) / n)) U (𝓝 (d * (Q u - Q l))) :=
    ((hQ u).sub (hQ l)).const_mul _
  have hlim' : Tendsto (fun n : ℕ => u - l + ((d : ℝ) + 1) / n) U (𝓝 (u - l)) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => u - l) U (𝓝 (u - l))).add
      ((tendsto_const_div_atTop_nhds_zero_nat ((d : ℝ) + 1)).mono_left hl)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto hlim hlim' ?_
  filter_upwards [hl (eventually_gt_atTop 0)] with n hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set A := labelMembers (S n) ⌊u * n⌋₊ d q \ labelMembers (S n) ⌊l * n⌋₊ d q
  have hA := card_mul_le_of_same_label hd A q (lo := ⌊l * n⌋₊ + 1) (hi := ⌊u * n⌋₊) (by
    intro z hz
    obtain ⟨hzu, hzl⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hz1, hzle, hzS, hzq⟩ := mem_labelMembers.mp hzu
    refine ⟨?_, hzle, hzq⟩
    by_contra! hlt
    exact hzl (mem_labelMembers.mpr ⟨hz1, by omega, hzS, hzq⟩))
  have hfl : ⌊l * n⌋₊ ≤ ⌊u * n⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hlu hn'.le)
  have hA' : d * A.card ≤ ⌊u * n⌋₊ - ⌊l * n⌋₊ + d := by omega
  have hA'' : (d : ℝ) * A.card ≤ ((⌊u * n⌋₊ : ℝ) - ⌊l * n⌋₊) + d := by
    have := (Nat.cast_le (α := ℝ)).mpr hA'
    push_cast [Nat.cast_sub hfl] at this
    exact this
  have hsd : ((labelMembers (S n) ⌊u * n⌋₊ d q).card : ℝ) ≤
      A.card + (labelMembers (S n) ⌊l * n⌋₊ d q).card := by
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have hfloor := floor_sub_floor_le (mul_le_mul_of_nonneg_right hlu hn'.le)
  have hdn : ((d : ℝ) + 1) / n * n = d + 1 := div_mul_cancel₀ _ hn'.ne'
  have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← sub_div, ← mul_div_assoc, div_le_iff₀ hn']
  linarith [mul_le_mul_of_nonneg_left hsd hd']

/-- **Counts to masses.** If, for every `ε > 0`, the members of a class through `(u - ε) n` and
not through `(l + ε) n` eventually number at most `(δ + ε) n`, then
`d (Q(u) - Q(l)) ≤ d δ`. -/
theorem classMass_sub_le {d : ℕ} (hd : 0 < d) {q : ZMod d} {Q : ℝ → ℝ}
    (hQ : ∀ t : ℝ, Tendsto (fun n => ((labelMembers (S n) ⌊t * n⌋₊ d q).card : ℝ) / n) U
      (𝓝 (Q t)))
    (hl : (U : Filter ℕ) ≤ atTop) {l u δ : ℝ}
    (hcount : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in U,
      ((labelMembers (S n) ⌊(u - ε) * n⌋₊ d q).card : ℝ) -
        (labelMembers (S n) ⌊(l + ε) * n⌋₊ d q).card ≤ (δ + ε) * n) :
    d * (Q u - Q l) ≤ d * δ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmid (ε : ℝ) (hε : 0 < ε) : Q (u - ε) - Q (l + ε) ≤ δ + ε := by
    refine le_of_tendsto_of_tendsto ((hQ (u - ε)).sub (hQ (l + ε))) tendsto_const_nhds ?_
    filter_upwards [hcount ε hε, hl (eventually_gt_atTop 0)] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← sub_div, div_le_iff₀ hn']
    exact hn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (d + 2) := by positivity
  have h₁ := classMass_len hd hQ hl (u - ε / (d + 2)) u (by linarith)
  have h₂ := classMass_len hd hQ hl l (l + ε / (d + 2)) (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left (hmid _ hε') hd'.le
  have h₄ : ((d : ℝ) + 2) * (ε / (d + 2)) = ε := mul_div_cancel₀ _ (by positivity)
  linarith

/-- `m (m + 1) / 2` is exact. -/
theorem triangle_cast (m : ℕ) : ((m * (m + 1) / 2 : ℕ) : ℝ) = m * (m + 1) / 2 := by
  rw [Nat.cast_div_charZero (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))]
  norm_num

/-- **The Lev deficit.** For a donor of type `(d, κ)`, `d κ p ≤ w ≤ d (κ + 1) p`, the limiting
miss count of the `h`-fold sums is `Σ_{i<h} (w/d - min(w/d, (i + 1) p))`; times `d` it is
`m w - m (m + 1) d p / 2` with `m = min(h, κ)`. -/
theorem deficit_eq {d κ : ℕ} {p w : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hw₁ : d * κ * p ≤ w)
    (hw₂ : w ≤ d * (κ + 1) * p) (h : ℕ) :
    d * ∑ i ∈ Finset.range h, (w / d - min (w / d) ((i + 1) * p)) =
      (min h κ : ℕ) * w - ((min h κ * (min h κ + 1) / 2 * d : ℕ) : ℝ) * p := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdinv : (d : ℝ) * (d : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hd'.ne'
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases Nat.lt_or_ge h κ with hh | hh
    · have hle : ((h : ℝ) + 1) * p ≤ w / d := by
        have hcast : (h : ℝ) + 1 ≤ κ := by exact_mod_cast hh
        rw [le_div_iff₀ hd']
        nlinarith [mul_le_mul_of_nonneg_right hcast (mul_nonneg hp hd'.le)]
      rw [min_eq_left hh.le, min_eq_left (show h + 1 ≤ κ by omega), min_eq_right hle]
      simp only [Nat.cast_mul, triangle_cast]
      push_cast
      linear_combination w * hdinv
    · have hle : w / d ≤ ((h : ℝ) + 1) * p := by
        have hcast : (κ : ℝ) ≤ h := by exact_mod_cast hh
        rw [div_le_iff₀ hd']
        nlinarith [mul_le_mul_of_nonneg_right hcast (mul_nonneg hp hd'.le)]
      rw [min_eq_right hh, min_eq_right (show κ ≤ h + 1 by omega), min_eq_left hle, sub_self,
        mul_zero, add_zero]

/-- **The shadow lemma for one class.** Let the donor below `c₀` have the geometry `D` and the
miss bound of `T7.exists_shadowDonor`, let the targets be multiples of its step, and let the
members of the class `q` have masses `Q`. If every arity pair `(k, h)` compatible with the label
`c` (`d ∣ k c + h g`) has `k q + h ρ = 0` modulo `d`, the class satisfies the length, forbidden
and charge facts of the certificate. -/
theorem classFacts (hP : StandingProfile U S P a) (ha : 0 ≤ a) {c₀ : ℝ} (hp0 : 0 < P c₀)
    (D : A15.DonorGeometry U S a c₀ (P c₀))
    (hmiss : ∀ (j h : ℕ) (q : ZMod D.step), 1 ≤ j →
      (∀ᶠ n : ℕ in U, (n : ZMod D.step) = j * q + h * D.residue) →
      ∀ l u : ℝ, 1 - h * (a + D.span) ≤ j * l → j * u ≤ 1 - h * a → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in U, ((labelMembers (S n) ⌊(u - ε) * n⌋₊ D.step q).card : ℝ) -
            (labelMembers (S n) ⌊(l + ε) * n⌋₊ D.step q).card ≤
          (∑ i ∈ Finset.range h, (D.span / D.step - min (D.span / D.step) ((i + 1) * P c₀)) +
            ε) * n)
    (hn0 : ∀ᶠ n : ℕ in U, (n : ZMod D.step) = 0) {g c : ℕ} {q : ZMod D.step}
    (hkey : ∀ k h : ℕ, D.step ∣ k * c + h * g → (k : ZMod D.step) * q + h * D.residue = 0)
    {Q : ℝ → ℝ}
    (hQ : ∀ t : ℝ, Tendsto (fun n => ((labelMembers (S n) ⌊t * n⌋₊ D.step q).card : ℝ) / n) U
      (𝓝 (Q t))) :
    T7Z2.ClassFacts D.step D.parameter g c a (P c₀) D.span Q := by
  classical
  have hd : 0 < D.step := D.positive.1
  have hd' : (0 : ℝ) < D.step := by exact_mod_cast hd
  have hl := hP.le_atTop
  refine ⟨fun l u hlu => classMass_len hd hQ hl l u hlu, ?_, ?_⟩
  · intro k h hk hdvd hh l u hlo hhi
    -- the reflected block starts at a nonnegative scale
    have hκ : (1 : ℝ) ≤ D.parameter := by exact_mod_cast D.positive.2
    have hA : 0 ≤ (h : ℝ) * a + 2 * D.parameter * D.span -
        D.parameter * (D.parameter + 1) * D.step * P c₀ := by
      have h₁ : (0 : ℝ) ≤ (D.parameter - 1) * (D.parameter * (D.step * P c₀)) :=
        mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) hp0.le))
      have h₂ := mul_le_mul_of_nonneg_left D.packing.1
        (by positivity : (0 : ℝ) ≤ 2 * D.parameter)
      have h₃ : (0 : ℝ) ≤ h * a := mul_nonneg (Nat.cast_nonneg _) ha
      linarith
    have hcount : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in U,
        ((labelMembers (S n) ⌊(u - ε) * n⌋₊ D.step q).card : ℝ) -
          (labelMembers (S n) ⌊(l + ε) * n⌋₊ D.step q).card ≤ (0 + ε) * n := by
      intro ε hε
      have hkε : 0 < (k : ℝ) * ε := mul_pos (by exact_mod_cast hk) hε
      have havoid := D.avoids_repeated_reflection hP (h := h) (j := k) (r := q) (l := l + ε)
        (u := u - ε) hh (by linarith)
        (hn0.mono fun n hn => by rw [hn]; linear_combination -(hkey k h hdvd))
        (by linarith) (by linarith)
      filter_upwards [havoid] with n hn
      have hsub : labelMembers (S n) ⌊(u - ε) * n⌋₊ D.step q ⊆
          labelMembers (S n) ⌊(l + ε) * n⌋₊ D.step q := by
        intro z hz
        obtain ⟨hz1, hzle, hzS, hzq⟩ := mem_labelMembers.mp hz
        refine mem_labelMembers.mpr ⟨hz1, ?_, hzS, hzq⟩
        by_contra! hlt
        exact hn z hzS hzq (Nat.lt_of_floor_lt hlt).le (T7.le_of_le_floor hz1 hzle)
      have hcard : ((labelMembers (S n) ⌊(u - ε) * n⌋₊ D.step q).card : ℝ) ≤
          (labelMembers (S n) ⌊(l + ε) * n⌋₊ D.step q).card := by
        exact_mod_cast Finset.card_le_card hsub
      linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]
    have hle := classMass_sub_le hd hQ hl hcount
    by_contra! hgt
    have := mul_pos hd' (sub_pos.mpr hgt)
    linarith
  · intro k h hk hdvd _ l u hlo hhi
    have hle := classMass_sub_le hd hQ hl (hmiss k h q hk
      (hn0.mono fun n hn => by rw [hn]; linear_combination -(hkey k h hdvd)) l u hlo hhi)
    rwa [deficit_eq hd hp0.le D.packing.1 D.packing.2.1] at hle

/-! ## The triples -/

/-- **The unsaturated triples.** On the bands of case B, three cutoffs `23/60 - i a` (`i ≤ 3`,
`i + j + k ≥ 1`) within the budget `1 + a` carry at most `a`. A saturated triple of excess
`δ > 0` and order `e ≥ 8` makes every member up to `(1 - Σ t + 2a + e δ) n - o(n) > c n` a
multiple of `e`, so `e p ≤ c - a`, while `8 π(a) > c - a` for `a ≥ 4/45`. -/
theorem unsaturatedTriple (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 4 / 45 ≤ a) (ha' : a ≤ 179 / 2000) (hp : -217 / 1000 + 5 * a / 2 < P (23 / 60 - 3 * a))
    {i j k : ℕ} (hi : i ≤ 3) (hj : j ≤ 3) (hk : k ≤ 3) (hijk : 1 ≤ i + j + k)
    (hbud : (23 / 60 - i * a) + (23 / 60 - j * a) + (23 / 60 - k * a) ≤ 1 + a) :
    windowMass P a (23 / 60 - i * a) + windowMass P a (23 / 60 - j * a) +
      windowMass P a (23 / 60 - k * a) ≤ a := by
  classical
  by_contra! hsat
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  have hy := leastPositive_actualPeriod hP ha0
  have hcast (m : ℕ) (hm : m ≤ 3) : (m : ℝ) * a ≤ 3 * a :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ha0.le
  have hijk' := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ i + j + k by exact_mod_cast hijk)
    ha0.le
  let tt : Fin 3 → ℝ := ![23 / 60 - i * a, 23 / 60 - j * a, 23 / 60 - k * a]
  have hsumt : ∑ m, tt m = (23 / 60 - i * a) + (23 / 60 - j * a) + (23 / 60 - k * a) := by
    rw [Fin.sum_univ_three]
    rfl
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P (fun n => leastPositive (S n)) a
    (fun n => n) 1 3 tt hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun m => by fin_cases m <;> simp [tt] <;> linarith [hcast i hi, hcast j hj, hcast k hk])
    (by rw [hsumt]; exact hbud)
  set δ := windowMass P a (23 / 60 - i * a) + windowMass P a (23 / 60 - j * a) +
    windowMass P a (23 / 60 - k * a) - a with hδdef
  have hδ : 0 < δ := by linarith
  have hsum : ∑ m, windowMass P a (tt m) = a + δ := by
    rw [Fin.sum_univ_three]
    change windowMass P a (23 / 60 - i * a) + windowMass P a (23 / 60 - j * a) +
      windowMass P a (23 / 60 - k * a) = a + δ
    rw [hδdef]
    ring
  obtain ⟨e, b, A, θ, he, -, hθ, -, ⟨-, he8⟩, -, -, -, hpure⟩ :=
    saturatedTriple U S P a (fun n => leastPositive (S n)) a δ tt T hP h420 hy hTlim hTbud
      (fun m m' h => Eventually.of_forall (hTnest m m' h)) hsum hδ
  rw [hsumt] at hpure
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have he8' : (8 : ℝ) ≤ e := by exact_mod_cast he8
  have heδ : 0 < (e : ℝ) * δ := mul_pos he' hδ
  -- the members below the donor cutoff are multiples of `e`
  set c : ℝ := 23 / 60 - 3 * a with hcdef
  have hc : 0 ≤ c := by linarith
  have hp0 : 0 < P c := by linarith
  have hgap : 0 < (1 - ((23 / 60 - i * a) + (23 / 60 - j * a) + (23 / 60 - k * a)) + 2 * a +
      e * δ) - c := by linarith
  have hev : ∀ᶠ n : ℕ in U,
      (e : ℝ) * prefixDensity (S n) n c ≤ c - (leastPositive (S n) : ℝ) / n + e / n := by
    filter_upwards [hpure, hθ.eventually (gt_mem_nhds hgap),
      (hP.toIsProfile.tendsto c).eventually (lt_mem_nhds hp0), hl (eventually_gt_atTop 0)]
      with n hpn hθn hcn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hθn' := (div_lt_iff₀ hn').mp hθn
    have hmem : ∀ z ∈ prefixMembers (S n) ⌊c * n⌋₊,
        leastPositive (S n) ≤ z ∧ z ≤ ⌊c * n⌋₊ ∧ (z : ZMod e) = 0 := by
      intro z hz
      obtain ⟨⟨hz1, hzc⟩, hzS⟩ := mem_prefixMembers.mp hz
      have hzc' : (z : ℝ) ≤ c * n := T7.le_of_le_floor hz1 hzc
      refine ⟨Nat.sInf_le ⟨hz1, hzS⟩, hzc, ?_⟩
      by_contra hz0
      have hzn : z ≤ n := by
        have : (z : ℝ) ≤ n := by
          linarith [mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) hn'.le]
        exact_mod_cast this
      have := hpn z hzS hzn hz0
      linarith
    obtain ⟨z₀, hz₀⟩ : (prefixMembers (S n) ⌊c * n⌋₊).Nonempty := by
      rw [← Finset.card_pos, card_prefixMembers]
      rw [prefixDensity] at hcn
      by_contra! h0
      rw [Nat.le_zero.mp h0, Nat.cast_zero, zero_div] at hcn
      exact lt_irrefl _ hcn
    have hx := hmem z₀ hz₀
    have hcard := card_mul_le_of_same_label he _ 0 hmem
    have hreal : (e : ℝ) * (prefixMembers (S n) ⌊c * n⌋₊).card ≤
        c * n - leastPositive (S n) + e := by
      have h₁ := (Nat.cast_le (α := ℝ)).mpr hcard
      push_cast [Nat.cast_sub (hx.1.trans hx.2.1)] at h₁
      have h₂ := Nat.floor_le (mul_nonneg hc hn'.le)
      linarith
    rw [prefixDensity, ← card_prefixMembers]
    calc (e : ℝ) * ((prefixMembers (S n) ⌊c * n⌋₊).card / n)
        = (e * (prefixMembers (S n) ⌊c * n⌋₊).card) / n := by ring
      _ ≤ (c * n - leastPositive (S n) + e) / n := div_le_div_of_nonneg_right hreal hn'.le
      _ = c - (leastPositive (S n) : ℝ) / n + e / n := by
        rw [add_div, sub_div, mul_div_assoc, div_self hn'.ne', mul_one]
  have hle := le_of_tendsto_of_tendsto ((hP.toIsProfile.tendsto c).const_mul (e : ℝ))
    ((tendsto_const_nhds.sub hP.scale).add
      ((tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hl)) hev
  have h8 := mul_le_mul_of_nonneg_right he8' hp0.le
  linarith

/-! ## Case B -/

/-- **Case B of Z2 on a piece.** A band of the certificate `T7Z2` that passes, on the bands of
case B: a bottom donor of mass above `π(a)` gives `P(23/60) ≤ 1/12`. -/
theorem z2_le_of_piece {Pc : T7Z2.Piece} (hbasic : Pc.basicOK = true)
    (hent : ∀ e ∈ Pc.entries, e.ok Pc.lo Pc.hi Pc.hmax = true)
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hlo : (Pc.lo.val : ℝ) ≤ a)
    (hhi : a ≤ (Pc.hi.val : ℝ)) (ha : 4 / 45 ≤ a) (ha' : a ≤ 179 / 2000)
    (hp : -217 / 1000 + 5 * a / 2 < P (23 / 60 - 3 * a)) : P (23 / 60) ≤ 1 / 12 := by
  classical
  by_contra! hH
  have ha0 : 0 < a := by linarith
  have hl := hP.le_atTop
  have hc : (0 : ℝ) ≤ 23 / 60 - 3 * a := by linarith
  have hp0 : 0 < P (23 / 60 - 3 * a) := by linarith
  have hpos : ∀ᶠ n in U, 0 < leastPositive (S n) := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha0)] with n hn
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl 0 hn
  obtain ⟨D, hmiss⟩ := T7.exists_shadowDonor hP hc hp0 hpos
  have hd1 := D.positive.1
  have : NeZero D.step := ⟨by omega⟩
  obtain ⟨hd420, u, hu, huρ, hmain⟩ := T7Z2.Piece.sound hbasic hent hlo hhi hp hd1
    D.positive.2 (ZMod.val_lt D.residue) D.packing.1 D.packing.2.1
    (by linarith [D.packing.2.2])
  have hn0 : ∀ᶠ n : ℕ in U, (n : ZMod D.step) = 0 :=
    h420.mono fun n hn => (ZMod.natCast_eq_zero_iff n D.step).mpr (hd420.trans hn)
  -- no compatible block straddles the target
  have hthr : ∀ h : ℕ, 2 * D.parameter ≤ h → D.step ∣ h * Nat.gcd D.residue.val D.step →
      1 ≤ h * a + 2 * D.parameter * D.span - D.parameter * (D.parameter + 1) * D.step *
          P (23 / 60 - 3 * a) ∨
        h * a + (h - 2 * D.parameter) * D.span + D.parameter * (D.parameter + 1) * D.step *
          P (23 / 60 - 3 * a) ≤ 1 := by
    intro h hh hdvd
    have hzero : (h : ZMod D.step) * D.residue = 0 := by
      have h₁ : D.step ∣ h * D.residue.val :=
        hdvd.trans (Nat.mul_dvd_mul_left h (Nat.gcd_dvd_left _ _))
      have h₂ := (ZMod.natCast_eq_zero_iff _ _).mpr h₁
      rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h₂
    have hclass : ∀ᶠ n : ℕ in U,
        (n : ZMod D.step) = ((h + 0 + 0 : ℕ) : ZMod D.step) * D.residue := by
      filter_upwards [hn0] with n hn
      rw [hn, add_zero, add_zero, hzero]
    rcases D.cannot_straddle h 0 0 hh hclass with hle | hle
    · left
      push_cast at hle
      linarith
    · right
      push_cast at hle
      linarith
  -- the class masses
  have hQex (q : ZMod D.step) (t : ℝ) : ∃ L : ℝ, Tendsto
      (fun n : ℕ => ((labelMembers (S n) ⌊t * n⌋₊ D.step q).card : ℝ) / n) U (𝓝 L) := by
    have hbd : ∀ n : ℕ, 0 ≤ ((labelMembers (S n) ⌊t * n⌋₊ D.step q).card : ℝ) / n ∧
        ((labelMembers (S n) ⌊t * n⌋₊ D.step q).card : ℝ) / n ≤ |t| := by
      intro n
      refine ⟨by positivity, ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn']
      have h₁ : (labelMembers (S n) ⌊t * n⌋₊ D.step q).card ≤ ⌊t * n⌋₊ := by
        calc _ ≤ (Finset.Icc 1 ⌊t * n⌋₊).card := Finset.card_le_card fun z hz =>
              Finset.mem_Icc.mpr ⟨(mem_labelMembers.mp hz).1, (mem_labelMembers.mp hz).2.1⟩
          _ = ⌊t * n⌋₊ := by simp
      have h₂ : (⌊t * n⌋₊ : ℝ) ≤ |t| * n := by
        rcases le_or_gt 0 (t * n) with ht | ht
        · exact (Nat.floor_le ht).trans (mul_le_mul_of_nonneg_right (le_abs_self t) hn'.le)
        · rw [Nat.floor_of_nonpos ht.le, Nat.cast_zero]
          positivity
      exact (Nat.cast_le.mpr h₁).trans h₂
    obtain ⟨L, -, -, hL⟩ := boundedTendsto U _ 0 |t| (Eventually.of_forall hbd)
    exact ⟨L, hL⟩
  choose Qz hQz using hQex
  have hPsum (t : ℝ) : P t = ∑ q : ZMod D.step, Qz q t := by
    refine tendsto_nhds_unique (hP.toIsProfile.tendsto t)
      ((tendsto_finsetSum Finset.univ fun q _ => hQz q t).congr fun n => ?_)
    simp only [prefixDensity, ← Finset.sum_div, ← Nat.cast_sum, sum_labelMembers_card]
  -- labels `c` of the classes `c u⁻¹`
  have hcop : Nat.Coprime u D.step := hu
  set v : ZMod D.step := ((ZMod.unitOfCoprime u hcop)⁻¹ : (ZMod D.step)ˣ).val with hvdef
  have hvu : v * (u : ZMod D.step) = 1 := by
    rw [hvdef, ← ZMod.coe_unitOfCoprime u hcop]
    exact Units.inv_mul _
  have hug : (u : ZMod D.step) * D.residue = (Nat.gcd D.residue.val D.step : ZMod D.step) := by
    have h₁ := (ZMod.natCast_eq_natCast_iff' (u * D.residue.val) (Nat.gcd D.residue.val D.step)
      D.step).mpr huρ
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val] at h₁
  have hkey (c k h : ℕ) (hdvd : D.step ∣ k * c + h * Nat.gcd D.residue.val D.step) :
      (k : ZMod D.step) * ((c : ZMod D.step) * v) + h * D.residue = 0 := by
    have h₁ := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h₁
    linear_combination v * h₁ - (h : ZMod D.step) * D.residue * hvu + v * h * hug
  have hre (t t' : ℝ) : ∑ c ∈ Finset.range D.step,
      (Qz ((c : ZMod D.step) * v) t - Qz ((c : ZMod D.step) * v) t') =
        ∑ x : ZMod D.step, (Qz x t - Qz x t') := by
    refine Finset.sum_nbij' (fun c => (c : ZMod D.step) * v) (fun x => (x * u).val)
      (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt _))
      (fun c hc => ?_) (fun x _ => ?_) (fun _ _ => rfl)
    · rw [mul_assoc, hvu, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hc)]
    · rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm (u : ZMod D.step), hvu, mul_one]
  -- the facts of the rows
  set X : ℕ → ℝ := fun i => windowMass P a (23 / 60 - i * a) with hXdef
  have hX (i : ℕ) : X i = P (23 / 60 - i * a) - P (23 / 60 - ((i + 1 : ℕ) : ℝ) * a) := by
    simp only [X, windowMass]
    congr 2
    push_cast
    ring
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hy := leastPositive_actualPeriod hP ha0
  have htop (i : ℕ) (hi : i ≤ 3) : 0 ≤ 23 / 60 - i * a := by
    have := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ 3 by exact_mod_cast hi) ha0.le
    linarith
  have hfacts : T7Z2.Facts D.step D.parameter (Nat.gcd D.residue.val D.step) a
      (P (23 / 60 - 3 * a)) D.span X := by
    refine ⟨?_, fun i j k hi hj hk hijk hbud => unsaturatedTriple hP h420 ha ha' hp hi hj hk hijk
      hbud, fun i j hi hj => T7.cap420 U S P a _ a hP h420 hH (by linarith) hy _ _ (htop i hi)
      (htop j hj), ⟨fun c t => Qz ((c : ZMod D.step) * v) t, fun i _ => ?_, fun c _ =>
      classFacts hP ha0.le hp0 D hmiss hn0 (hkey c) (hQz _)⟩⟩
    · rw [hX 3, hzero (23 / 60 - ((3 + 1 : ℕ) : ℝ) * a) (by push_cast; linarith), sub_zero]
      norm_num
    · rw [hX i, hPsum (23 / 60 - i * a), hPsum (23 / 60 - ((i + 1 : ℕ) : ℝ) * a),
        ← Finset.sum_sub_distrib]
      exact (hre _ _).symm
  have hbound := hmain hthr X hfacts
  have e₀ := hX 0
  have e₁ := hX 1
  have e₂ := hX 2
  norm_num at e₀ e₁ e₂
  linarith

/-- **Case B of Z2**, by the two bands of the certificate `T7Z2`. -/
theorem z2CaseB : Z2CaseB := by
  intro U S P a hP h420 hband hp
  have hval (n d : ℕ) : (((⟨n, d⟩ : NQ).val : ℚ) : ℝ) = n / (d + 1) := by
    simp only [NQ.val, NQ.den]
    push_cast
    ring
  rcases hband with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine z2_le_of_piece T7Z2.piece_b6_basicOK T7Z2.piece_b6_entries hP h420 ?_ ?_ h₁
      (by linarith) hp
    · change (((⟨4, 44⟩ : NQ).val : ℚ) : ℝ) ≤ a
      rw [hval]
      norm_num
      linarith
    · change a ≤ (((⟨4267, 47999⟩ : NQ).val : ℚ) : ℝ)
      rw [hval]
      norm_num
      linarith
  · refine z2_le_of_piece T7Z2.piece_b7_basicOK T7Z2.piece_b7_entries hP h420 ?_ ?_
      (by linarith) h₂ hp
    · change (((⟨12803, 143999⟩ : NQ).val : ℚ) : ℝ) ≤ a
      rw [hval]
      norm_num
      linarith
    · change a ≤ (((⟨179, 1999⟩ : NQ).val : ℚ) : ℝ)
      rw [hval]
      norm_num
      linarith

end Erdos361.A2
