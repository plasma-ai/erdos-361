module

public import Erdos361.UpperBound.Outer.Bands.NormalizedTrim
public import Erdos361.UpperBound.Outer.CandidateBounds
import Erdos361.UpperBound.Outer.Counting
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Lev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The refined trim for actual offending prefixes -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361

private theorem repeatedSumset_mem_submonoid {S : AddSubmonoid ℕ} {X : Finset ℕ} {H z : ℕ}
    (hX : ∀ y ∈ X, y ∈ S) (hz : z ∈ H • X) : z ∈ S := by
  induction H generalizing z with
  | zero =>
    have hz0 : z = 0 := by simpa only [zero_nsmul, Finset.mem_zero] using hz
    exact hz0 ▸ S.zero_mem
  | succ H ih =>
    rw [succ_nsmul, Finset.mem_add] at hz
    obtain ⟨v, hv, y, hy, rfl⟩ := hz
    exact S.add_mem (ih hv) (hX _ hy)

/-- The band base is at most twice the join baseline. -/
theorem bandBase_le_two_baseline {k : ℕ} {s : ℝ} (hk : 2 ≤ k) (hs : s ≤ 1/(k : ℝ)) :
    bandBase k s ≤ 2*bandBaseline k := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold bandBase bandBaseline
  refine max_le ?_ ?_
  · have h : (0 : ℝ) ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    linarith
  · calc s-1/((k : ℝ)+1) ≤ 1/(k : ℝ)-1/((k : ℝ)+1) := sub_le_sub_right hs _
         _ ≤ 2*(1/(((k : ℝ)+1)*((k : ℝ)+2))) := by
           field_simp
           nlinarith [sq_nonneg ((k : ℝ)-2)]

/-- At any fixed excess the large-minimum branch is eventually impossible.
The three numerical inputs can be checked without evaluating a radical. -/
theorem bandTrim_eventually {k : ℕ} {s A ε : ℝ} (hk : 18 ≤ k)
    (hs : 1/((k : ℝ)+1) ≤ s) (hs' : s ≤ 1/(k : ℝ)) (hε : 0 < ε)
    (hA₀ : 2*bandBaseline k ≤ A) (hA₁ : A ≤ 1/(k : ℝ))
    (hAθ : (if k < 28 then (3/2 : ℝ) else 1)*bandBaseline k ≤ A)
    (hquad : bandJoin k ^ 2 - (1+bandJoin k)*bandBaseline k +
       (if k < 28 then (3/2 : ℝ) else 1)*A*bandBaseline k ≤ A^2) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : AddSubmonoid ℕ) (x : ℕ), n ∉ S → x ∈ S → 0 < x →
      (∀ y ∈ S, 0 < y → x ≤ y) →
      n*(lowCutoffCandidate s n + ε) < (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) → (x : ℝ)/n ≤ A := by
  classical
  let B := bandBase k s
  let θ : ℝ := if k < 28 then 3/2 else 1
  have hB₀ : 0 < bandBaseline k := by unfold bandBaseline; positivity
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hkR : (18 : ℝ) ≤ k := by exact_mod_cast hk
  have hs18 : s ≤ 1/18 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have hA18 : A ≤ 1/18 := hA₁.trans (one_div_le_one_div_of_le (by norm_num) hkR)
  have hs2 : s ≤ 1/2 := hs18.trans (by norm_num)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; split_ifs <;> norm_num
  have hθ2 : θ ≤ 3/2 := by dsimp [θ]; split_ifs <;> norm_num
  have hA : 0 ≤ A := by linarith
  have hBLE (n : ℕ) : B ≤ lowCutoffCandidate s n :=
    bandBase_le_lowCutoffCandidate (by omega) hs hs' hs2 n
  by_contra! hfail
  let G : Set ℕ := {n | ∃ (S : AddSubmonoid ℕ) (x : ℕ), n ∉ S ∧ x ∈ S ∧ 0 < x ∧
    (∀ y ∈ S, 0 < y → x ≤ y) ∧
    n*(lowCutoffCandidate s n + ε) < (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ∧ A < (x : ℝ)/n}
  have hfreq : ∃ᶠ n in atTop, n ∈ G := by
    exact hfail
  have : (atTop ⊓ 𝓟 G).NeBot := frequently_iff_neBot.mp hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 G)
  have hUle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 G := Ultrafilter.of_le _
  have hUtop : (U : Filter ℕ) ≤ atTop := hUle.trans inf_le_left
  have hG : ∀ᶠ n in (U : Filter ℕ), n ∈ G := hUle.trans inf_le_right (mem_principal_self G)
  have hchoose : ∀ n ∈ G, ∃ (S : AddSubmonoid ℕ) (x : ℕ), n ∉ S ∧ x ∈ S ∧ 0 < x ∧
      (∀ y ∈ S, 0 < y → x ≤ y) ∧
      n*(lowCutoffCandidate s n + ε) < (semigroupPrefixCard S ⌊s*n⌋₊ : ℝ) ∧ A < (x : ℝ)/n :=
    fun _ hn => hn
  choose! S x hS hxS hx hmin hex hlarge using hchoose
  let E (n : ℕ) := ⌊s*n⌋₊
  let X (n : ℕ) := (Finset.Icc 1 (E n)).filter (· ∈ S n)
  let y (n : ℕ) := if h : (X n).Nonempty then (X n).max' h else 0
  have hdata : ∀ᶠ n in (U : Filter ℕ),
      0 < n ∧ x n ∈ X n ∧ y n ∈ X n ∧ X n ⊆ Finset.Icc (x n) (y n) ∧
      B+ε ≤ ((X n).card : ℝ)/n ∧ (y n : ℝ)/n ≤ s := by
    filter_upwards [hG, hUtop (eventually_gt_atTop 0)] with n hnG hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 < ((X n).card : ℝ) := by
      have he := hex n hnG
      change n*(lowCutoffCandidate s n+ε) < ((X n).card : ℝ) at he
      exact (mul_pos hnR (by linarith [hBLE n])).trans he
    have hne : (X n).Nonempty := Finset.card_pos.mp (by exact_mod_cast hc)
    have hy : y n = (X n).max' hne := by simp [y, hne]
    have hyX : y n ∈ X n := hy ▸ Finset.max'_mem _ hne
    have hm (z : ℕ) (hz : z ∈ X n) : 1 ≤ z ∧ z ≤ E n ∧ z ∈ S n := by
      obtain ⟨hI, hzS⟩ := Finset.mem_filter.mp hz
      exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hzS⟩
    have hxle (z : ℕ) (hz : z ∈ X n) : x n ≤ z := hmin n hnG z (hm z hz).2.2 (hm z hz).1
    refine ⟨hn, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hx n hnG, (hxle _ hyX).trans (hm _ hyX).2.1⟩, hxS n hnG⟩, hyX,
      fun z hz => Finset.mem_Icc.mpr ⟨hxle z hz, hy ▸ Finset.le_max' _ _ hz⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hnR]
      have h := hex n hnG
      change (n : ℝ) * (lowCutoffCandidate s n + ε) < (X n).card at h
      nlinarith [mul_le_mul_of_nonneg_right (hBLE n) hnR.le]
    · rw [div_le_iff₀ hnR]
      exact (Nat.cast_le.mpr (hm _ hyX).2.1).trans (Nat.floor_le (by positivity))
  obtain ⟨a, haA, haS, halim⟩ := Shared.boundedTendsto U (fun n => (x n : ℝ)/n) A s (by
    filter_upwards [hG, hdata] with n hnG h
    refine ⟨(hlarge n hnG).le, ?_⟩
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp (h.2.2.2.1 h.2.1)).2)
      (Nat.cast_nonneg n)).trans h.2.2.2.2.2)
  obtain ⟨b, hb0, hbS, hblim⟩ := Shared.boundedTendsto U (fun n => (y n : ℝ)/n) 0 s (by
    filter_upwards [hdata] with n h
    exact ⟨by positivity, h.2.2.2.2.2⟩)
  obtain ⟨m, hm, _, hmlim⟩ := Shared.boundedTendsto U (fun n => ((X n).card : ℝ)/n) (B+ε) s (by
    filter_upwards [hdata] with n h
    refine ⟨h.2.2.2.2.1, ?_⟩
    have hcount : (X n).card ≤ E n := Shared.semigroupPrefixCard_le_self (S n) (E n)
    have hnR : (0 : ℝ) < n := by exact_mod_cast h.1
    rw [div_le_iff₀ hnR]
    exact (Nat.cast_le.mpr hcount).trans (Nat.floor_le (by positivity)))
  have hspan : Tendsto (fun n => (((y n-x n : ℕ) : ℝ)/n)) U (𝓝 (b-a)) := by
    apply (hblim.sub halim).congr'
    filter_upwards [hdata] with n h
    rw [Nat.cast_sub (Finset.mem_Icc.mp (h.2.2.2.1 h.2.2.1)).1, sub_div]
  obtain ⟨d, κ, ρ, hd, hκ, _, _, hdlim, hκlo, hκhi, hfill, hlims⟩ :=
    Shared.levLimitingBlock U X x y m a (b-a) hUtop (hdata.mono fun _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
      hmlim (by linarith) halim hspan
  let : NeZero d := ⟨by omega⟩
  have hcompat : ∀ᶠ n in (U : Filter ℕ), Nat.gcd (x n) d ∣ n := by
    filter_upwards [hG, hdata, hdlim] with n hnG hn hh
    by_contra hnd
    let g := Nat.gcd (x n) d
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hcount : (X n).card ≤ E n / g := by
      change (X n).card ≤ (E n - 0) / g
      apply card_le_div (a := 0) (b := E n) hg
      intro z hz
      obtain ⟨hI, _⟩ := Finset.mem_filter.mp hz
      have hxz := (Finset.mem_Icc.mp (hn.2.2.2.1 hz)).1
      have hdvd : d ∣ z-x n := by rw [← hh.1]; exact Finset.gcd_dvd hz
      have hgz : g ∣ z := by
        have h₁ := Nat.dvd_add (Nat.gcd_dvd_left (x n) d) ((Nat.gcd_dvd_right (x n) d).trans hdvd)
        convert h₁ using 1
        omega
      exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, Nat.modEq_zero_iff_dvd.mpr hgz⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hC := div_le_lowCutoffCandidate hs0 hs2 hn.1 hg hnd
    have h₁ : ((X n).card : ℝ) ≤ (E n : ℝ)/g := (Nat.cast_le.mpr hcount).trans Nat.cast_div_le
    have h₂ : (E n : ℝ)/g ≤ (n : ℝ)*(s/g) := by
      rw [mul_div_assoc', mul_comm (n : ℝ) s]
      exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
    have h₃ := h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left hC hnR.le))
    have he := hex n hnG
    change n*(lowCutoffCandidate s n+ε) < ((X n).card : ℝ) at he
    nlinarith [mul_pos hnR hε]
  obtain ⟨τ, _, hτ⟩ := Shared.boundedEventuallyConst U (fun n => n%d) d
    (Eventually.of_forall fun n => (Nat.mod_lt n (by omega)).le)
  obtain ⟨n₀, hg₀, hr₀, hτ₀⟩ :=
    (hcompat.and ((hdlim.mono fun _ h => h.2.2).and hτ)).exists
  obtain ⟨r, hmod⟩ := exists_mul_modEq_of_gcd_dvd (by omega : 0 < d) hg₀
  have htarget : ∀ᶠ n : ℕ in (U : Filter ℕ), (n : ZMod d) = (r : ZMod d)*ρ := by
    have hc₀ : (n₀ : ZMod d) = (r : ZMod d)*ρ := by
      have h := (ZMod.natCast_eq_natCast_iff (r*x n₀) n₀ d).mpr hmod
      rwa [Nat.cast_mul, hr₀, eq_comm] at h
    filter_upwards [hτ] with n hn
    rw [← hc₀]
    apply (ZMod.natCast_eq_natCast_iff n n₀ d).mpr
    exact hn.trans hτ₀.symm
  have haB : B ≤ a := (bandBase_le_two_baseline (by omega) hs').trans (hA₀.trans haA)
  have hAstep : θ*B ≤ 2*A := by
    nlinarith [mul_le_mul_of_nonneg_left (bandBase_le_two_baseline (by omega) hs') hθ0]
  have hslope : 1/((k : ℝ)+1)+θ*A ≤ 1 := by
    have h := mul_le_mul hθ2 hA18 hA (by norm_num : (0 : ℝ) ≤ 3/2)
    have h' : 1/((k : ℝ)+1) ≤ 1/18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have htrim := band_trim_quadratic_of_le hs haA hslope hAstep hquad
  have hlo : (κ : ℝ)*((d : ℝ)*m) ≤ b-a := by linarith
  rcases levTrim_normalized hk hs hs' (hA.trans haA) haB (show B < m by linarith) hbS hd hκ
    hlo (by linarith only [hκhi]) htrim r with hhit | ⟨hd₁, hhit⟩
  · obtain ⟨H, hH, hHr, hleft, hright⟩ := hhit
    obtain ⟨hL, hR⟩ := hlims H
    let L (n : ℕ) := H*x n+d*levEndpoint ((y n-x n)/d) (X n).card
    let Q (n : ℕ) := d*levEndpoint ((y n-x n)/d) (X n).card
    let Z (n : ℕ) : ℝ := ((H*y n : ℕ) : ℝ) - Q n
    have hZ : Tendsto (fun n => Z n / n) U _ := hR.congr fun n => (sub_div _ _ _).symm
    have hhits := Shared.strictStraddle (U : Filter ℕ) S d (fun n => L n) Z _ _ hUtop hL hZ
      (by linarith only [hleft]) (by linarith only [hright]) (by
      filter_upwards [hfill H hH, htarget] with n hn hT z hLz hRz hz
      have hcoef := (ZMod.natCast_eq_natCast_iff H r d).mpr hHr
      have hmem : z ∈ H • X n := hn z (by rwa [hcoef, ← hT]) (by exact_mod_cast hLz) (by
        change (z : ℝ) ≤ ((H*y n : ℕ) : ℝ) - Q n at hRz
        have ha : (z : ℝ)+(d*levEndpoint ((y n-x n)/d) (X n).card : ℕ) ≤ (H*y n : ℕ) :=
          by change (z : ℝ) + Q n ≤ _; linarith only [hRz]
        exact_mod_cast ha)
      exact repeatedSumset_mem_submonoid (fun _ hz => (Finset.mem_filter.mp hz).2) hmem)
    obtain ⟨n, h₁, h₂⟩ := (hG.and hhits).exists
    exact hS n h₁ h₂
  · obtain ⟨H, hH, hleft, hwidth⟩ := hhit
    obtain ⟨hL, hR⟩ := hlims H
    have hlt := hL.eventually (gt_mem_nhds (show _ < (1 : ℝ) by linarith only [hleft]))
    have hwlim := (hR.sub hL).sub halim
    have hw := hwlim.eventually (lt_mem_nhds (show (0 : ℝ) < _ by linarith only [hwidth]))
    obtain ⟨n, hnG, h₁, h₂, h₃, hfilln⟩ :=
      (hG.and ((hdata.mono fun _ hn => hn.1).and (hlt.and (hw.and (hfill H hH))))).exists
    let L := H*x n+d*levEndpoint ((y n-x n)/d) (X n).card
    let Q := d*levEndpoint ((y n-x n)/d) (X n).card
    let Z := H*y n-Q
    have hnR : (0 : ℝ) < n := by exact_mod_cast h₁
    have hLn : L ≤ n := by
      have h := (div_lt_iff₀ hnR).mp h₂
      change (L : ℝ) < 1 * n at h
      rw [one_mul] at h
      exact_mod_cast h.le
    have hLZ : L+x n ≤ Z := by
      change (0 : ℝ) < ((H*y n : ℕ) : ℝ) / n - (Q : ℝ)/n - (L : ℝ)/n - (x n : ℝ)/n at h₃
      rw [← sub_div, ← sub_div, ← sub_div] at h₃
      have hh₁ := (lt_div_iff₀ hnR).mp h₃
      have hh₂ : (L : ℝ)+x n+Q ≤ (H*y n : ℕ) := by linarith
      have hh₃ : L+x n+Q ≤ H*y n := by exact_mod_cast hh₂
      omega
    have hxpos := hx n hnG
    obtain ⟨z, hzL, hzZ, hzn, hmod⟩ := exists_pad_in_interval hxpos hLn hLZ
    have : Subsingleton (ZMod d) := hd₁ ▸ inferInstanceAs (Subsingleton (ZMod 1))
    have hzfill : z ∈ H • X n := hfilln z (Subsingleton.elim _ _) hzL (by
      change z + Q ≤ H * y n
      change z ≤ H * y n - Q at hzZ
      change L + x n ≤ H * y n - Q at hLZ
      omega)
    exact hS n hnG (Shared.padding (S n) (x n) z n (hxS n hnG)
      (repeatedSumset_mem_submonoid (fun _ hz => (Finset.mem_filter.mp hz).2) hzfill) hzn hmod)

end Erdos361
