module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Certificates.Row0FixedTop.Cover
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases

/-! # The paired early supports of a fixed top

Two early supports `X` and `Y` of the fixed top support `D`, at complementary thresholds, add
into `D` by physical addition. In the actual stabilizer quotient of `4X + 4Y` the reflected
half word caps their rank sum. Where that cap exceeds `5/17` of the order, a larger density
forces full lifts of the quotient sumset `W` into `D`, and an extra point of `D` above a class
outside `W`. The pair search `Certificates.Row0FixedTop.pair_extra_excluded` rules out every
such configuration.
-/

@[expose] public section

open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row0

/-- The iterated sumset of a family is its finite sum. -/
private theorem sumFinset_eq_sum {G : Type} [AddCommMonoid G] [DecidableEq G] :
    ∀ {k : ℕ} (A : Fin k → Finset G), sumFinset A = ∑ i, A i
  | 0, A => by simp [sumFinset, Finset.singleton_zero]
  | k + 1, A => by rw [sumFinset, Fin.sum_univ_castSucc, sumFinset_eq_sum]

/-- The full fiber of residues modulo `e` over one residue of a divisor `d`. -/
private def fiber {e d : ℕ} [NeZero e] (hd : d ∣ e) (v : ZMod d) : Finset (ZMod e) :=
  Finset.univ.filter (fun x => ZMod.castHom hd (ZMod d) x = v)

/-- Each full fiber has `e / d` elements. -/
private theorem fiber_card {e d : ℕ} [NeZero e] [NeZero d] (hd : d ∣ e) (v : ZMod d) :
    (fiber hd v).card * d = e := by
  let π := (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.castHom_surjective hd
  have hv (t : ZMod d) : (fiber hd t).card = (fiber hd v).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range π (hsurj t) (hsurj v)
  have hsum : (Finset.univ : Finset (ZMod e)).card = ∑ t : ZMod d, (fiber hd t).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (π x))
  rw [Finset.sum_congr rfl (fun t _ => hv t), Finset.sum_const, Finset.card_univ,
    Finset.card_univ, ZMod.card, ZMod.card, smul_eq_mul] at hsum
  rw [Nat.mul_comm]
  exact hsum.symm

/-- The small orders where the pair cap needs the search, with the rank sum forced to the cap. -/
private theorem small_pair_order {d r : ℕ} (hd : d ≤ 27) (hd₀ : 0 < d) (hnd : ¬ d ∣ 60060)
    (hbig : 5 * d < 17 * r) (hcap : 4 * r + (2 - d % 2) ≤ d + 6) :
    (d = 8 ∨ d = 9 ∨ d = 16 ∨ d = 19 ∨ d = 23 ∨ d = 27) ∧ 17 * r ≤ 5 * d + 16 ∧
      2 + (d - 2 - (2 - d % 2)) / 4 ≤ r := by
  interval_cases d <;> omega

/-- **Fixed-top pair cap.** Early supports `X, Y` containing zero with `X + Y ⊆ D`, where the
fourfold sumset of `D` is aperiodic and omits a target divisible by `60060`, have rank sum at
most `5/17` of an order `e ≥ 28`. -/
theorem fixedTop_pair_card {e n : ℕ} [NeZero e] (he : 28 ≤ e) (hn : 60060 ∣ n)
    {D X Y : Finset (ZMod e)} (hX0 : (0 : ZMod e) ∈ X) (hY0 : (0 : ZMod e) ∈ Y)
    (hXY : X + Y ⊆ D) (hap : Aperiodic ((D + D) + (D + D)))
    (hmiss : (n : ZMod e) ∉ (D + D) + (D + D)) :
    17 * (X.card + Y.card) ≤ 5 * e := by
  classical
  let F : Fin 8 → Finset (ZMod e) := ![X, X, X, X, Y, Y, Y, Y]
  have hF : sumFinset F = ((X + Y) + (X + Y)) + ((X + Y) + (X + Y)) := by
    rw [sumFinset_eq_sum]
    simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    abel
  have hFmiss : (n : ZMod e) ∉ sumFinset F := by
    rw [hF]
    exact fun h => hmiss (Finset.add_subset_add (Finset.add_subset_add hXY hXY)
      (Finset.add_subset_add hXY hXY) h)
  have hFne (i : Fin 8) : (F i).Nonempty := by
    fin_cases i <;> first | exact ⟨0, hX0⟩ | exact ⟨0, hY0⟩
  obtain ⟨d, hde, hd₀, hpre, haper, -, -, hsize⟩ :=
    Shared.kneserZModQuotient e 8 F (by norm_num) hFne
  let _ : NeZero d := ⟨hd₀.ne'⟩
  let π := ZMod.castHom hde (ZMod d)
  have hπ (x : ZMod e) : (ZMod.cast x : ZMod d) = π x := rfl
  let X' := X.image π
  let Y' := Y.image π
  let W := X' + Y'
  have hX'0 : (0 : ZMod d) ∈ X' := Finset.mem_image.mpr ⟨0, hX0, map_zero π⟩
  have hY'0 : (0 : ZMod d) ∈ Y' := Finset.mem_image.mpr ⟨0, hY0, map_zero π⟩
  have hW0 : (0 : ZMod d) ∈ W := Finset.mem_add.mpr ⟨0, hX'0, 0, hY'0, add_zero 0⟩
  have hF' : sumFinset (fun i => (F i).image (ZMod.cast : ZMod e → ZMod d)) =
      (W + W) + (W + W) := by
    rw [sumFinset_eq_sum]
    simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    change X' + (X' + (X' + (X' + (Y' + (Y' + (Y' + Y')))))) =
      ((X' + Y') + (X' + Y')) + ((X' + Y') + (X' + Y'))
    abel
  have hWmiss : (n : ZMod d) ∉ (W + W) + (W + W) := by
    rw [← hF', ← ZMod.cast_natCast hde n]
    exact fun h => hFmiss ((hpre _).mpr h)
  have hWap : Aperiodic ((W + W) + (W + W)) := hF' ▸ haper
  have h4zero : (0 : ZMod d) ∈ (W + W) + (W + W) := by
    have h2 : (0 : ZMod d) ∈ W + W := Finset.mem_add.mpr ⟨0, hW0, 0, hW0, add_zero 0⟩
    exact Finset.mem_add.mpr ⟨0, h2, 0, h2, add_zero 0⟩
  have hndvd : ¬ d ∣ n := fun h => hWmiss ((ZMod.natCast_eq_zero_iff n d).mpr h ▸ h4zero)
  have hnd : ¬ d ∣ 60060 := fun h => hndvd (h.trans hn)
  -- The reflected half word `2X' + 2Y'` and Kneser bound the rank sum.
  let H := (X' + X') + (Y' + Y')
  have hHW : (W + W) + (W + W) = H + H := by
    change ((X' + Y') + (X' + Y')) + ((X' + Y') + (X' + Y')) =
      ((X' + X') + (Y' + Y')) + ((X' + X') + (Y' + Y'))
    abel
  have hHap : Aperiodic H := Shared.Aperiodic.of_add (hHW ▸ hWap)
  have hHmiss : (n : ZMod d) ∉ H + H := hHW ▸ hWmiss
  have hEven : Even n := even_iff_two_dvd.mpr ((by norm_num : 2 ∣ 60060).trans hn)
  have hhalf : 2 * H.card + (2 - d % 2) ≤ d := by
    obtain ⟨hodd, heven⟩ := Shared.halfWordZMod d n H hHmiss
    rcases Nat.even_or_odd d with hde' | hdo
    · have := heven hde' hEven
      have : d % 2 = 0 := Nat.even_iff.mp hde'
      omega
    · have := hodd hdo
      have : d % 2 = 1 := Nat.odd_iff.mp hdo
      omega
  have hkneser : 2 * X'.card + 2 * Y'.card ≤ H.card + 3 := by
    let G : Fin 4 → Finset (ZMod d) := ![X', X', Y', Y']
    have hG : sumFinset G = H := by
      rw [sumFinset_eq_sum]
      simp only [G, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, add_zero]
      change X' + (X' + (Y' + Y')) = (X' + X') + (Y' + Y')
      abel
    have h := Shared.sum_card_le_of_aperiodic (k := 4) (by norm_num) G
      (fun i => by fin_cases i <;> first | exact ⟨0, hX'0⟩ | exact ⟨0, hY'0⟩) (hG ▸ hHap)
    simp only [G, hG, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    omega
  have hXd : X.card * d ≤ X'.card * e := hsize 0
  have hYd : Y.card * d ≤ Y'.card * e := hsize 4
  by_contra hbig
  push Not at hbig
  set r := X'.card + Y'.card with hr
  have hrank : 5 * d < 17 * r := by
    by_contra hsmall
    push Not at hsmall
    have h1 : 17 * (X.card + Y.card) * d ≤ 5 * e * d := by
      calc
        17 * (X.card + Y.card) * d = 17 * (X.card * d + Y.card * d) := by ring
        _ ≤ 17 * (X'.card * e + Y'.card * e) := by omega
        _ = (17 * r) * e := by rw [hr]; ring
        _ ≤ (5 * d) * e := Nat.mul_le_mul_right e hsmall
        _ = 5 * e * d := by ring
    exact absurd (Nat.le_of_mul_le_mul_right h1 hd₀) (not_le.mpr hbig)
  have hd27 : d ≤ 27 := by omega
  obtain ⟨hcases, hr17, hrcap⟩ := small_pair_order hd27 hd₀ hnd hrank (by omega)
  -- Every pair of fibers of `X` and `Y` over occupied classes overfills a kernel coset.
  set q := e / d with hq
  have he_eq : e = d * q := (Nat.mul_div_cancel' hde).symm
  have hfib (v : ZMod d) : (fiber hde v).card = q := by
    rw [hq]
    exact (Nat.div_eq_of_eq_mul_left hd₀ (fiber_card hde v).symm).symm
  let fX := fun v : ZMod d => X.filter (fun x => π x = v)
  let fY := fun v : ZMod d => Y.filter (fun y => π y = v)
  have hfX (v : ZMod d) : (fX v).card ≤ q := by
    rw [← hfib v]
    exact Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hfY (v : ZMod d) : (fY v).card ≤ q := by
    rw [← hfib v]
    exact Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hsumX : ∑ v ∈ X', (fX v).card = X.card := (Finset.card_eq_sum_card_image π X).symm
  have hsumY : ∑ v ∈ Y', (fY v).card = Y.card := (Finset.card_eq_sum_card_image π Y).symm
  have hvacX : ∑ v ∈ X', (q - (fX v).card) + X.card = X'.card * q := by
    rw [← hsumX, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel
      (hfX v), Finset.sum_const, smul_eq_mul]
  have hvacY : ∑ v ∈ Y', (q - (fY v).card) + Y.card = Y'.card * q := by
    rw [← hsumY, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel
      (hfY v), Finset.sum_const, smul_eq_mul]
  have hvac : r * q < X.card + Y.card + q := by
    have h17 : 17 * (r * q) ≤ 5 * e + 16 * q := by
      calc
        17 * (r * q) = (17 * r) * q := by ring
        _ ≤ (5 * d + 16) * q := Nat.mul_le_mul_right q hr17
        _ = 5 * (d * q) + 16 * q := by ring
        _ = 5 * e + 16 * q := by rw [← he_eq]
    omega
  have hover (x : ZMod d) (hx : x ∈ X') (y : ZMod d) (hy : y ∈ Y') :
      q < (fX x).card + (fY y).card := by
    have h1 := Finset.single_le_sum (f := fun v => q - (fX v).card) (fun _ _ => Nat.zero_le _) hx
    have h2 := Finset.single_le_sum (f := fun v => q - (fY v).card) (fun _ _ => Nat.zero_le _) hy
    have := hfX x
    have := hfY y
    have hrq : r * q = X'.card * q + Y'.card * q := by rw [hr]; ring
    omega
  have hlift (g : ZMod e) (hg : π g ∈ W) : g ∈ X + Y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp hg
    have hT₁ : fX x ⊆ fiber hde x := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    have hT₂ : (fY y).image (g - ·) ⊆ fiber hde x := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_sub, (Finset.mem_filter.mp hw).2, ← hxy]
      abel
    have hcard₂ : ((fY y).image (g - ·)).card = (fY y).card :=
      Finset.card_image_of_injective _ sub_right_injective
    obtain ⟨z, hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hT₁ hT₂
      (by rw [hfib, hcard₂]; exact hover x hx y hy)
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hz₂
    exact Finset.mem_add.mpr ⟨z, (Finset.mem_filter.mp hz₁).1, w, (Finset.mem_filter.mp hw).1,
      by rw [← hwz]; abel⟩
  have hliftD (g : ZMod e) (hg : π g ∈ W) : g ∈ D := hXY (hlift g hg)
  have hsec (w : ZMod d) : π ((w.val : ℕ) : ZMod e) = w := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  -- The quotient sumset has rank at least one below the cap.
  have hWcard : r - 1 ≤ W.card := by
    have hWap1 : Aperiodic W := Shared.Aperiodic.of_add (Shared.Aperiodic.of_add hWap)
    let G : Fin 2 → Finset (ZMod d) := ![X', Y']
    have hG : sumFinset G = W := by
      rw [sumFinset_eq_sum]
      simp [G, Fin.sum_univ_succ, W]
    have h := Shared.sum_card_le_of_aperiodic (k := 2) (by norm_num) G
      (fun i => by fin_cases i <;> first | exact ⟨0, hX'0⟩ | exact ⟨0, hY'0⟩) (hG ▸ hWap1)
    simp only [G, hG, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at h
    omega
  -- An aperiodic fourfold sumset forces a point of `D` above a class outside `W`.
  have hextra : ∃ y ∈ D, π y ∉ W := by
    by_contra hall
    push Not at hall
    let k : ZMod e := (d : ZMod e)
    have hk : k ≠ 0 := by
      intro h
      have := Nat.le_of_dvd hd₀ ((ZMod.natCast_eq_zero_iff d e).mp h)
      omega
    have hπk : π k = 0 := by
      change π (d : ZMod e) = 0
      rw [map_natCast, ZMod.natCast_self]
    have hshift (g : ZMod e) (c : ZMod e) (hc : π c = 0) (hg : g ∈ D) : g + c ∈ D :=
      hliftD _ (by rw [map_add, hc, add_zero]; exact hall g hg)
    apply hk
    apply hap
    ext z
    rw [Finset.mem_vadd_finset]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp ht
      obtain ⟨a, ha, b', hb', rfl⟩ := Finset.mem_add.mp hu
      refine Finset.mem_add.mpr ⟨(a + k) + b', Finset.mem_add.mpr ⟨a + k, hshift a k hπk ha, b',
        hb', rfl⟩, w, hw, ?_⟩
      change a + k + b' + w = k + (a + b' + w)
      abel
    · intro hz
      refine ⟨z - k, ?_, by change k + (z - k) = z; abel⟩
      obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨a, ha, b', hb', rfl⟩ := Finset.mem_add.mp hu
      have ha' : a + -k ∈ D := hshift a (-k) (by rw [map_neg, hπk, neg_zero]) ha
      rw [← sub_eq_add_neg] at ha'
      refine Finset.mem_add.mpr ⟨(a - k) + b', Finset.mem_add.mpr ⟨a - k, ha', b', hb', rfl⟩,
        w, hw, ?_⟩
      abel
  obtain ⟨y₀, hy₀D, hy₀W⟩ := hextra
  set v := π y₀ with hv
  have hn4 : (n : ZMod e) ∉ (D + D) + (D + D) := hmiss
  have hcast_n : π (n : ZMod e) = (n : ZMod d) := map_natCast π n
  have h₁ : (n : ZMod d) ∉ v +ᵥ ((W + W) + W) := by
    intro h
    obtain ⟨s, hs, hvs⟩ := Finset.mem_vadd_finset.mp h
    obtain ⟨t, ht, w₃, hw₃, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp ht
    let x₁ : ZMod e := (w₁.val : ℕ)
    let x₂ : ZMod e := (w₂.val : ℕ)
    have hx₃ : (n : ZMod e) - y₀ - x₁ - x₂ ∈ D := hliftD _ (by
      rw [map_sub, map_sub, map_sub, hcast_n, ← hv, hsec, hsec, ← hvs]
      convert hw₃ using 1
      change v + (w₁ + w₂ + w₃) - v - w₁ - w₂ = w₃
      abel)
    exact hn4 (Finset.mem_add.mpr ⟨y₀ + x₁, Finset.mem_add.mpr ⟨y₀, hy₀D, x₁,
      hliftD _ (by rw [hsec]; exact hw₁), rfl⟩, x₂ + ((n : ZMod e) - y₀ - x₁ - x₂),
      Finset.mem_add.mpr ⟨x₂, hliftD _ (by rw [hsec]; exact hw₂), _, hx₃, rfl⟩, by abel⟩)
  have h₂ : (n : ZMod d) ∉ (v + v) +ᵥ (W + W) := by
    intro h
    obtain ⟨s, hs, hvs⟩ := Finset.mem_vadd_finset.mp h
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp hs
    let x₁ : ZMod e := (w₁.val : ℕ)
    have hx₂ : (n : ZMod e) - y₀ - y₀ - x₁ ∈ D := hliftD _ (by
      rw [map_sub, map_sub, map_sub, hcast_n, ← hv, hsec, ← hvs]
      convert hw₂ using 1
      change v + v + (w₁ + w₂) - v - v - w₁ = w₂
      abel)
    exact hn4 (Finset.mem_add.mpr ⟨y₀ + y₀, Finset.mem_add.mpr ⟨y₀, hy₀D, y₀, hy₀D, rfl⟩,
      x₁ + ((n : ZMod e) - y₀ - y₀ - x₁),
      Finset.mem_add.mpr ⟨x₁, hliftD _ (by rw [hsec]; exact hw₁), _, hx₂, rfl⟩, by abel⟩)
  have h₃ : (n : ZMod d) ∉ (v + v + v) +ᵥ W := by
    intro h
    obtain ⟨w₁, hw₁, hvs⟩ := Finset.mem_vadd_finset.mp h
    have hx₁ : (n : ZMod e) - y₀ - y₀ - y₀ ∈ D := hliftD _ (by
      rw [map_sub, map_sub, map_sub, hcast_n, ← hv, ← hvs]
      convert hw₁ using 1
      change v + v + v + w₁ - v - v - v = w₁
      abel)
    exact hn4 (Finset.mem_add.mpr ⟨y₀ + y₀, Finset.mem_add.mpr ⟨y₀, hy₀D, y₀, hy₀D, rfl⟩,
      y₀ + ((n : ZMod e) - y₀ - y₀ - y₀),
      Finset.mem_add.mpr ⟨y₀, hy₀D, _, hx₁, rfl⟩, by abel⟩)
  have hb : ((n % d : ℕ) : ZMod d) = (n : ZMod d) := ZMod.natCast_mod n d
  have hpos : 0 < n % d := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hgcd : Nat.gcd d 60060 ∣ n % d :=
    (Nat.dvd_mod_iff (Nat.gcd_dvd_left d 60060)).mpr ((Nat.gcd_dvd_right d 60060).trans hn)
  have hcap : Certificates.Row0FixedTop.pairRank d - 1 ≤ W.card := by
    change 2 + (d - 2 - (2 - d % 2)) / 4 - 1 ≤ W.card
    omega
  exact Certificates.Row0FixedTop.pair_extra_excluded hcases hpos (Nat.mod_lt n hd₀) hgcd hW0
    hcap (by rwa [hb]) hy₀W (by rwa [hb]) (by rwa [hb]) (by rwa [hb])

end Erdos361.Row0
